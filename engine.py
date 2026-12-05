import json
import os
import sys
import urllib.error
import urllib.request

MASK = (1 << 64) - 1
FA = 0x0101010101010101
FH = 0x8080808080808080
MATE = 100000
INF = 1000000
ADV = (0, 3, 7, 13, 21, 32, 48, 80)
CEN = (0, 2, 4, 5, 5, 4, 2, 0)
MAN = (17, 31, 27, 33, 43, 51, 46, 4, 17, 27, 6, 38, 37, 31, 12, 22, 35, 16, 19, 33, 24, 23, 22, 32, 27, 28, 34, 25, 31, 19, 24, 44, 40, 8, 41, 32, 22, 41, 25, 40, 42, 68, 27, 62, 28, 52, 51, 56, 74, 57, 97, 78, 89, 50, 100, 67, 0, 0, 0, 0, 0, 0, 0, 0)
KING = (-21, 0, 10, 0, 6, 0, -2, 0, 0, 15, 0, 12, 0, 18, 0, 20, 26, 0, 25, 0, 10, 0, 8, 0, 0, 9, 0, 27, 0, 21, 0, 4, 28, 0, 26, 0, 28, 0, 8, 0, 0, 16, 0, 23, 0, 25, 0, 15, 5, 0, 20, 0, 21, 0, 11, 0, 0, 10, 0, 15, 0, 22, 0, 11)
DIRS = ((7, FA, FH), (9, FH, FA), (-7, FH, FA), (-9, FA, FH))
URL = ""


class Abort(Exception):
    pass


TT = {}
KILL = [0] * 512
HIST = [0] * 4096
NODES = 0
BUDGET = 8000


def sh(b, d, m):
    if d > 0:
        return (b & ~m) << d & MASK
    return (b & ~m) >> -d


def jumps_dir(movers, enemy, empty, d, m1, m2):
    adj = sh(movers, d, m1) & enemy
    land = sh(adj, d, m1) & empty
    tmp = sh(land, -d, m2)
    jmp = sh(tmp, -d, m2) & movers
    out = []
    j = jmp
    while j:
        lb = j & -j
        j ^= lb
        a = sh(lb, d, m1)
        t = sh(a, d, m1)
        out.append((lb.bit_length() - 1, t.bit_length() - 1, a.bit_length() - 1))
    return out


def apply_jump(bm, bk, wm, wk, black, frm, to, mid):
    fb = 1 << frm
    tb = 1 << to
    mb = 1 << mid
    crowned = False
    if black:
        king = bool((bk >> frm) & 1)
        if king:
            nbk = bk ^ fb ^ tb
            nbm = bm
        elif to >= 56:
            nbk = bk | tb
            nbm = bm ^ fb
            crowned = True
        else:
            nbm = bm ^ fb ^ tb
            nbk = bk
        if mb & wk:
            nwk = wk ^ mb
            nwm = wm
        else:
            nwm = wm ^ mb
            nwk = wk
    else:
        king = bool((wk >> frm) & 1)
        if king:
            nwk = wk ^ fb ^ tb
            nwm = wm
        elif to < 8:
            nwk = wk | tb
            nwm = wm ^ fb
            crowned = True
        else:
            nwm = wm ^ fb ^ tb
            nwk = wk
        if mb & bk:
            nbk = bk ^ mb
            nbm = bm
        else:
            nbm = bm ^ mb
            nbk = bk
    return nbm, nbk, nwm, nwk, crowned, king


def add_move(out, path, caps, ek):
    v = 10000 + 100 * caps.bit_count() + 100 * (caps & ek).bit_count()
    out.append((v, path[0], path[-1], caps, path))


def chain(bm, bk, wm, wk, black, sq, king, path, caps, out, ek):
    if black:
        enemy = wm | wk
    else:
        enemy = bm | bk
    empty = ~(bm | bk | wm | wk) & MASK
    pb = 1 << sq
    dirs = DIRS if king else (DIRS[0:2] if black else DIRS[2:4])
    found = False
    for d, m1, m2 in dirs:
        a = sh(pb, d, m1) & enemy
        if not a:
            continue
        t = sh(a, d, m1) & empty
        if not t:
            continue
        found = True
        mid = a.bit_length() - 1
        to = t.bit_length() - 1
        nbm, nbk, nwm, nwk, crowned, _k = apply_jump(bm, bk, wm, wk, black, sq, to, mid)
        if crowned:
            add_move(out, path + (to,), caps | a, ek)
        else:
            chain(nbm, nbk, nwm, nwk, black, to, king, path + (to,), caps | a, out, ek)
    if not found:
        add_move(out, path, caps, ek)


def first_jump(bm, bk, wm, wk, black, frm, to, mid, out, ek):
    nbm, nbk, nwm, nwk, crowned, king = apply_jump(bm, bk, wm, wk, black, frm, to, mid)
    caps = 1 << mid
    if crowned:
        add_move(out, (frm, to), caps, ek)
    else:
        chain(nbm, nbk, nwm, nwk, black, to, king, (frm, to), caps, out, ek)


def add_quiet(dest, d, m2, out):
    while dest:
        lb = dest & -dest
        dest ^= lb
        to = lb.bit_length() - 1
        frm = sh(lb, -d, m2).bit_length() - 1
        out.append((0, frm, to, 0, (frm, to)))


def gen(bm, bk, wm, wk, black):
    if black:
        men = bm
        kings = bk
        enemy = wm | wk
        ek = wk
        md = (DIRS[0], DIRS[1])
    else:
        men = wm
        kings = wk
        enemy = bm | bk
        ek = bk
        md = (DIRS[2], DIRS[3])
    empty = ~(bm | bk | wm | wk) & MASK
    out = []
    for d, m1, m2 in md:
        for frm, to, mid in jumps_dir(men, enemy, empty, d, m1, m2):
            first_jump(bm, bk, wm, wk, black, frm, to, mid, out, ek)
    for d, m1, m2 in DIRS:
        for frm, to, mid in jumps_dir(kings, enemy, empty, d, m1, m2):
            first_jump(bm, bk, wm, wk, black, frm, to, mid, out, ek)
    if out:
        return out
    for d, m1, m2 in md:
        add_quiet(sh(men, d, m1) & empty, d, m2, out)
    for d, m1, m2 in DIRS:
        add_quiet(sh(kings, d, m1) & empty, d, m2, out)
    return out


def apply_move(bm, bk, wm, wk, black, frm, to, caps):
    fb = 1 << frm
    tb = 1 << to
    if black:
        if (bk >> frm) & 1:
            nbk = bk ^ fb ^ tb
            nbm = bm
        elif to >= 56:
            nbk = bk | tb
            nbm = bm ^ fb
        else:
            nbm = bm ^ fb ^ tb
            nbk = bk
        nwm = wm & ~caps
        nwk = wk & ~caps
    else:
        if (wk >> frm) & 1:
            nwk = wk ^ fb ^ tb
            nwm = wm
        elif to < 8:
            nwk = wk | tb
            nwm = wm ^ fb
        else:
            nwm = wm ^ fb ^ tb
            nwk = wk
        nbm = bm & ~caps
        nbk = bk & ~caps
    return nbm, nbk, nwm, nwk


def evaluate(bm, bk, wm, wk, black, nc):
    s = 0
    b = bm
    while b:
        lb = b & -b
        b ^= lb
        s += 100 + MAN[lb.bit_length() - 1]
    b = bk
    while b:
        lb = b & -b
        b ^= lb
        s += 200 + KING[lb.bit_length() - 1]
    b = wm
    while b:
        lb = b & -b
        b ^= lb
        s -= 100 + MAN[(lb.bit_length() - 1) ^ 56]
    b = wk
    while b:
        lb = b & -b
        b ^= lb
        s -= 200 + KING[lb.bit_length() - 1]
    empty = ~(bm | bk | wm | wk) & MASK
    bs = (sh(bm | bk, 7, FA) | sh(bm | bk, 9, FH) | sh(bk, -7, FH) | sh(bk, -9, FA)) & empty
    ws = (sh(wm | wk, -7, FH) | sh(wm | wk, -9, FA) | sh(wk, 7, FA) | sh(wk, 9, FH)) & empty
    s += 3 * (bs.bit_count() - ws.bit_count())
    if nc >= 20:
        s = s * (40 - nc) // 20
    if black:
        return s + 6
    return -s + 6


def order(moves, ttmove, ply):
    if ttmove:
        for j in range(len(moves)):
            mv = moves[j]
            if mv[1] * 64 + mv[2] == ttmove:
                moves[j] = (30000, mv[1], mv[2], mv[3], mv[4])
                break
    if ply < 256:
        k0 = KILL[ply * 2]
        k1 = KILL[ply * 2 + 1]
    else:
        k0 = 0
        k1 = 0
    for j in range(len(moves)):
        mv = moves[j]
        if mv[0] >= 10000:
            continue
        p = mv[1] * 64 + mv[2]
        if p == k0:
            ns = 9000
        elif p == k1:
            ns = 8500
        else:
            ns = HIST[p]
            if ns > 8000:
                ns = 8000
        if ns:
            moves[j] = (ns, mv[1], mv[2], mv[3], mv[4])
    moves.sort(reverse=True)


def qsearch(bm, bk, wm, wk, black, alpha, beta, ply, nc, plies):
    global NODES
    NODES += 1
    if (NODES & 1023) == 0 and NODES > BUDGET:
        raise Abort
    if nc >= 40:
        return 0
    stand = evaluate(bm, bk, wm, wk, black, nc)
    if stand >= beta:
        return beta
    if stand > alpha:
        alpha = stand
    if ply > 120:
        return alpha
    moves = gen(bm, bk, wm, wk, black)
    if not moves:
        return -MATE + ply
    if moves[0][3] == 0:
        return alpha
    if plies >= 400:
        return 0
    moves.sort(reverse=True)
    for mv in moves:
        nbm, nbk, nwm, nwk = apply_move(bm, bk, wm, wk, black, mv[1], mv[2], mv[3])
        s = -qsearch(nbm, nbk, nwm, nwk, not black, -beta, -alpha, ply + 1, 0, plies + 1)
        if s > alpha:
            alpha = s
        if alpha >= beta:
            return beta
    return alpha


def search(bm, bk, wm, wk, black, alpha, beta, depth, ply, nc, plies):
    global NODES
    NODES += 1
    if (NODES & 1023) == 0 and NODES > BUDGET:
        raise Abort
    if nc >= 40:
        return 0
    key = bm | bk << 64 | wm << 128 | wk << 192
    if black:
        key |= 1 << 256
    ent = TT.get(key)
    if ent is not None and ent[0] >= depth:
        s = ent[2]
        if s > MATE - 1000:
            s -= ply
        elif s < -MATE + 1000:
            s += ply
        if ent[1] == 0:
            return s
        if ent[1] == 1 and s >= beta:
            return s
        if ent[1] == 2 and s <= alpha:
            return s
    if depth <= 0:
        return qsearch(bm, bk, wm, wk, black, alpha, beta, ply, nc, plies)
    moves = gen(bm, bk, wm, wk, black)
    if not moves:
        return -MATE + ply
    if plies >= 400:
        return 0
    order(moves, ent[3] if ent else 0, ply)
    best = -INF
    bestmove = 0
    a0 = alpha
    for i in range(len(moves)):
        mv = moves[i]
        nbm, nbk, nwm, nwk = apply_move(bm, bk, wm, wk, black, mv[1], mv[2], mv[3])
        nnc = 0 if mv[3] else nc + 1
        if i == 0:
            s = -search(nbm, nbk, nwm, nwk, not black, -beta, -alpha, depth - 1, ply + 1, nnc, plies + 1)
        else:
            red = 0
            if depth >= 3 and i >= 4 and mv[3] == 0:
                red = 1
                if depth >= 6 and i >= 8:
                    red = 2
            s = -search(nbm, nbk, nwm, nwk, not black, -alpha - 1, -alpha, depth - 1 - red, ply + 1, nnc, plies + 1)
            if s > alpha:
                s = -search(nbm, nbk, nwm, nwk, not black, -beta, -alpha, depth - 1, ply + 1, nnc, plies + 1)
        if s > best:
            best = s
            bestmove = mv[1] * 64 + mv[2]
        if s > alpha:
            alpha = s
        if alpha >= beta:
            if mv[3] == 0 and ply < 256:
                k = ply * 2
                if KILL[k] != bestmove:
                    KILL[k + 1] = KILL[k]
                    KILL[k] = bestmove
                HIST[bestmove] += depth * depth
            break
    if len(TT) > 300000:
        TT.clear()
    if best <= a0:
        flag = 2
    elif best >= beta:
        flag = 1
    else:
        flag = 0
    s = best
    if s > MATE - 1000:
        s += ply
    elif s < -MATE + 1000:
        s -= ply
    TT[key] = (depth, flag, s, bestmove)
    return best


def root(bm, bk, wm, wk, black, nc, plies, depth):
    moves = gen(bm, bk, wm, wk, black)
    key = bm | bk << 64 | wm << 128 | wk << 192
    if black:
        key |= 1 << 256
    ent = TT.get(key)
    order(moves, ent[3] if ent else 0, 0)
    best = -INF
    bestmv = moves[0]
    alpha = -INF
    for i in range(len(moves)):
        mv = moves[i]
        nbm, nbk, nwm, nwk = apply_move(bm, bk, wm, wk, black, mv[1], mv[2], mv[3])
        nnc = 0 if mv[3] else nc + 1
        if i == 0:
            s = -search(nbm, nbk, nwm, nwk, not black, -INF, -alpha, depth - 1, 1, nnc, plies + 1)
        else:
            s = -search(nbm, nbk, nwm, nwk, not black, -alpha - 1, -alpha, depth - 1, 1, nnc, plies + 1)
            if s > alpha:
                s = -search(nbm, nbk, nwm, nwk, not black, -INF, -alpha, depth - 1, 1, nnc, plies + 1)
        if s > best:
            best = s
            bestmv = mv
        if s > alpha:
            alpha = s
    return best, bestmv


def choose(bm, bk, wm, wk, black, nc, plies):
    global NODES, BUDGET
    moves = gen(bm, bk, wm, wk, black)
    if not moves:
        return None
    if len(moves) == 1:
        return moves[0]
    pieces = (bm | bk | wm | wk).bit_count()
    if pieces >= 20:
        BUDGET = 6800
    elif pieces >= 14:
        BUDGET = 11900
    elif pieces >= 8:
        BUDGET = 20400
    elif pieces >= 4:
        BUDGET = 37400
    else:
        BUDGET = 59500
    NODES = 0
    best = moves[0]
    try:
        for d in range(1, 64):
            s, mv = root(bm, bk, wm, wk, black, nc, plies, d)
            best = mv
            if s > MATE - 100:
                break
    except Abort:
        pass
    return best


def parse_pos(p):
    parts = p.split(" ")
    s = parts[0]
    black = parts[1] == "b"
    nc = int(parts[2])
    bm = bk = wm = wk = 0
    for i, ch in enumerate(s):
        if ch == ".":
            continue
        r = i // 4
        f = (i % 4) * 2 + (r & 1)
        bit = 1 << (r * 8 + f)
        if ch == "b":
            bm |= bit
        elif ch == "B":
            bk |= bit
        elif ch == "w":
            wm |= bit
        else:
            wk |= bit
    return bm, bk, wm, wk, black, nc


def sq_name(sq):
    return "abcdefgh"[sq & 7] + str(sq // 8 + 1)


def move_str(path):
    return "".join(sq_name(s) for s in path)


def post(path, obj):
    data = json.dumps(obj).encode()
    req = urllib.request.Request(URL + path, data=data, headers={"Content-Type": "application/json"}, method="POST")
    try:
        with urllib.request.urlopen(req) as r:
            return r.status, json.loads(r.read())
    except urllib.error.HTTPError as e:
        return e.code, json.loads(e.read())
    except Exception:
        with urllib.request.urlopen(req) as r:
            return r.status, json.loads(r.read())


def main():
    global URL
    URL = os.environ.get("MAKEFUN_ENV_URL", "")
    if not URL:
        sys.stderr.write("no MAKEFUN_ENV_URL\n")
        return
    while True:
        st, g = post("/game", {})
        if st != 200 or g.get("status") == "done":
            return
        while g.get("status") == "your_move":
            bm, bk, wm, wk, black, nc = parse_pos(g["position"])
            plies = g.get("plies", 0)
            mv = choose(bm, bk, wm, wk, black, nc, plies)
            if mv is None:
                post("/resign", {"game": g["game"]})
                break
            ms = move_str(mv[4])
            legal = g.get("legal_moves") or []
            if legal and ms not in legal:
                sys.stderr.write("MISMATCH game %s pos %s mine %s legal %s\n" % (g["game"], g["position"], ms, legal))
                ms = legal[0]
            st, g = post("/move", {"game": g["game"], "move": ms})
            if st == 400:
                if legal:
                    st, g = post("/move", {"game": g["game"], "move": legal[0]})
                if st == 400:
                    post("/resign", {"game": g["game"]})
                    break
            if st != 200:
                return


main()
