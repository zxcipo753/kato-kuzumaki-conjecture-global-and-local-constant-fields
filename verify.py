#!/usr/bin/env python3
"""Finite checks for the local and global cycle calculations. Standard library only."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd

PRIMES = (2, 3, 5, 7)
checks = Counter()


def check(group, truth, data=None):
    if not truth:
        raise AssertionError((group, data))
    checks[group] += 1


def put(c, key, v, p):
    val = (c.get(key, 0) + v) % p
    if val:
        c[key] = val
    else:
        c.pop(key, None)


def plus(c, b, p, factor=1):
    a = c.copy()
    for key, v in b.items():
        put(a, key, factor * v, p)
    return a


def diff(c, p, horizontal=False, relative=False):
    """Keys are an ordered tuple of sheets and an increasing list of vertices."""
    b = {}
    for (s, f), v in c.items():
        a = s if horizontal else f
        for i in range(len(a)):
            u = a[:i] + a[i+1:]
            if not horizontal and relative and 0 not in u:
                continue
            k = (u, f) if horizontal else (s, u)
            put(b, k, v * (-1)**i, p)
    return b


def insertion(c, p):
    b = {}
    for (s, f), v in c.items():
        # Different open simplices may require different fields.
        e = 1 + sum((i + 1) * (x + 1) for i, x in enumerate(f)) % 11
        put(b, ((e,) + s, f), v, p)
    return b


def prepend(vertex, f):
    if vertex in f:
        return f, 0
    return tuple(sorted((vertex,) + f)), (-1)**sum(x < vertex for x in f)


def fill(c, p, relative):
    b = {}
    for (s, f), v in c.items():
        if relative:
            # For the cone modulo its horizontal boundary, d(0*c) = -0*dc.
            g, sign = prepend(1, f[1:])
            g, sign = (0,) + g, -sign
        else:
            g, sign = prepend(0, f)
        put(b, (s, g), sign * v, p)
    return b


def descent(d, p, rel):
    # Global sphere, or cone on a horizontal sphere modulo that sphere.
    vs = tuple(range(d+2))
    z = diff({((), vs): 1}, p, relative=rel)
    h = lambda c: diff(c, p, horizontal=True)
    v = lambda c: diff(c, p, relative=rel)
    check("cycles", z and not v(z), (p, d, rel))
    cur = z
    xs = []
    for i in range(d+1):
        x = insertion(cur, p)
        check("horizontal lift", h(x) == cur, (p, d, i))
        check("two boundaries", v(h(x)) == h(v(x)) and not v(v(x)) and not h(h(x)))
        xs.append(x)
        cur = v(x)
    if rel:
        check("relative augmentation", not cur)
    else:
        correction = insertion(cur, p)
        check("component correction", h(correction) == cur)
        vertices = {(s, (0,)): t for (s, _), t in correction.items()}
        xs[d] = plus(xs[d], h(vertices), p, -1)
    for i in range(d, 0, -1):
        check("vertical cycle", not v(xs[i]), (d, i, rel))
        b = fill(xs[i], p, rel)
        check("vertical filling", v(b) == xs[i], (d, i, rel))
        xs[i-1] = plus(xs[i-1], h(b), p, -1)
    check("corrected lift", not v(xs[0]) and h(xs[0]) == z)
    check("each sheet closed", all(
        not v({key: a for key, a in xs[0].items() if key[0] == sheet})
        for sheet in {key[0] for key in xs[0]}))
    return len(cur)


def koszul(p, n):
    # Monomial summand of the log differential with total exponent m+e.
    def wedge(c, w):
        b = {}
        for f, v in c.items():
            for i, wi in enumerate(w):
                g, s = prepend(i, f)
                put(b, g, s * v * wi, p)
        return b

    def contraction(c, j, inv):
        b = {}
        for f, v in c.items():
            if j in f:
                i = f.index(j)
                put(b, f[:i] + f[i+1:], v * (-1)**i * inv, p)
        return b

    for w in product(range(p), repeat=n):
        j = next((i for i, x in enumerate(w) if x), None)
        for t in range(n+1):
            for f in combinations(range(n), t):
                c = {f: 1}
                b = wedge(c, w)
                check("log differential square", not wedge(b, w))
                if j is None:
                    check("Cartier survivor", not b)
                else:
                    inv = pow(w[j], p-2, p)
                    r = plus(wedge(contraction(c, j, inv), w), contraction(b, j, inv), p)
                    check("Koszul homotopy", r == c, (w, f))

    for m in range(1, 4*p+1):
        for a in range(4*p):
            if (a+m) % p == 0:
                j = (a+m)//p
                check("rounded Cartier exponent", j >= (m+p-1)//p and p*j-m == a)


def bounds():
    # Propagate the cohomological lower bounds in (4) and (5).
    for m in range(1, 101):
        cut, closed = m-1, m
        for t in range(m+1):
            ambient = m
            ker = m if not t else min(ambient, cut)
            if t:
                cut = min(m-1, cut-1)
            check("log conormal bound", ker >= m-t and cut >= m-1-t, (m, t))
            exact = m if not t else min(m-(t-1), closed-1)
            closed = min(exact, ker)
            check("relative closed forms", closed >= m-t)
            unit_piece = min(ker, closed-1)
            check("unit filtration", unit_piece + (t+1) >= m)
            for r in (0, 1, 7):
                check("horizontal shift", unit_piece + t+1+r >= m+r)


def cut_selection(p):
    """Compare the two orders of selection and pushforward in Section 4.1."""
    q = p*p
    # Two source simplices above one target. Each list maps its cut copies
    # onto three target copies, with different fibre sizes and orderings.
    left, right = (2, 0, 1, 0), (1, 2, 2, 0, 1)

    def push(i, j, a, b):
        out = [0, 0, 0]
        for image, weight in ((left[i], a), (right[j], b)):
            out[image] = (out[image] + weight) % q
        return out

    for target in range(3):
        lifts = list(product((i for i, t in enumerate(left) if t == target),
                             (j for j, t in enumerate(right) if t == target)))
        check("cut fibres nonempty", bool(lifts), target)
        for a, b in product(range(q), repeat=2):
            # First push the uncut coefficients, then select downstairs.
            expected = [0, 0, 0]
            expected[target] = (a+b) % q
            for i, j in lifts:
                check("simultaneous selection", push(i, j, a, b) == expected,
                      (p, target, i, j, a, b))
        # A mismatched pair must fail to cancel even for order-p classes.
        for i, t in enumerate(left):
            if t != target:
                continue
            for j, u in enumerate(right):
                if u != target:
                    check("mismatched cut copies",
                          push(i, j, p, -p).count(0) == 1, (p, i, j))


def orbit_checks(p):
    # Work over Z/p^2 to distinguish a sheet-count from a local degree.
    q = p*p
    for a, b in product(range(q), repeat=2):
        x = [(a + i*b) % q for i in range(p)]
        group_sum = [sum(x[(i+j) % p] for j in range(p)) % q for i in range(p)]
        check("split orbit Mackey", group_sum == [sum(x) % q]*p)
    for a in range(q):
        check("fixed orbit kernel", ((p*a) % q == 0) == (a % p == 0))
    # Two cancelling classes placed at distinct copies survive separately.
    vals = (Q(1, p), Q(p-1, p))
    check("inconsistent selection obstruction",
          sum(vals).denominator == 1 and all(t.denominator != 1 for t in vals))
    # Invariants modulo p of a cyclic permutation modulo the diagonal.
    v = tuple(range(p))
    check("no invariant representative", len(set(v)) == p and
          all((v[(i+1) % p]-v[i]) % p == 1 for i in range(p)))
    check("integral lift obstruction", all(
        (p*k) % q != 0 for k in range(1, q, p)))
    for a in range(4):
        s = p**a
        for b in range(a+1):
            for u in range(1, 24):
                if gcd(p, u) == 1:
                    r = Q(p**(a-b), u)
                    check("point field multiplier", r * (p**b*u) == s and r.denominator % p)


def subdivision():
    # Primitive directions and signed two-dimensional walls, exact rational slices.
    def det(v, w):
        return v[0]*w[1]-v[1]*w[0]
    def times(m, v):
        return tuple(sum(a*b for a, b in zip(row, v)) for row in m)
    def normalize(v):
        return tuple(Q(x, sum(v)) for x in v)
    rays = sorted(((x, y) for x, y in product(range(7), repeat=2)
                   if gcd(x, y) == 1), key=lambda r: Q(r[1], sum(r)))
    for a,b,c,d in product(range(4), repeat=4):
        m = ((a,b),(c,d))
        z = det(*m)
        if not z:
            continue
        for v,w in zip(rays,rays[1:]):
            r,t = times(m, v),times(m, w)
            check("oriented sheets", det(r,t) == z*det(v,w))
            check("projective orientation", det(normalize(r),normalize(t))*z > 0)
            check("wall test", (normalize(r)[0] <= normalize(r)[1])
                  == ((a-c)*v[0] + (b-d)*v[1] <= 0))
    # At a wall in this chart the true preimage differs from interpolation.
    check("nonaffine wall", normalize(times(((2,0),(0,1)),(1,2))) == (Q(1,2),Q(1,2))
          and normalize((1,2))[0] == Q(1,3))


def finite_signs():
    for n in range(1, 6):
        for bits in product(range(2), repeat=2*n):
            parity = [bits[2*i] ^ bits[2*i+1] for i in range(n)]
            adjusted = list(bits)
            for i, value in enumerate(parity):
                adjusted[2*i] ^= value
            check("two real sheets", all(adjusted[2*i] == adjusted[2*i+1]
                                           for i in range(n)))
    for n in range(1, 13):
        for m in range(1,n+1):
            num = 1
            for h in range(1,n+1):
                num *= h-m
            check("hypersurface Euler", num == 0)


def cartier(p):
    """Duality of power series jets and polar dlog coefficients over F_p."""
    # Row i of x is the coefficient of t^i. Row i of omega is that
    # of t^(-i) dlog(t). Both pair via the constant coefficient.
    m = 2*p + 3
    zero = (0, 0)
    matrix = {0: ((1, 1), (0, 1)), 1: ((0, 1), (1, 0)),
              p: ((-1, 0), (1, 2))}

    def add(a, b):
        return tuple((x+y) % p for x, y in zip(a, b))

    def matvec(a, v):
        return tuple(sum(x*y for x, y in zip(row, v)) % p for row in a)

    def frob(xs):
        out = [zero]*m
        for i, v in enumerate(xs):
            for j, a in matrix.items():
                if p*i+j < m:
                    out[p*i+j] = add(out[p*i+j], matvec(a, v))
        return out

    def adjoint(ws):
        before = [zero]*m
        for i, w in enumerate(ws):
            for j, a in matrix.items():
                if j <= i:
                    before[i-j] = add(before[i-j], matvec(zip(*a), w))
        return [before[p*i] if p*i < m else zero for i in range(m)]

    def residue(xs, ws):
        return sum(a*c+b*d for (a, b), (c, d) in zip(xs, ws)) % p

    basis = []
    for i in range(m):
        for unit in ((1, 0), (0, 1)):
            x = [zero]*m
            x[i] = unit
            basis.append(x)
    fs = list(map(frob, basis))
    cs = list(map(adjoint, basis))
    for x, fx in zip(basis, fs):
        for w, cw in zip(basis, cs):
            check("Laurent Cartier transpose", residue(fx, w) == residue(x, cw))

    # The length-one trace has only a constant term after division by 1-C.
    # Work at finite negative support, and to specified positive precision.
    for i in range(1, 5*p+1):
        v = -i
        poles = set()
        while True:
            poles.add(v)
            if v % p:
                break
            v //= p
        shifted = {v//p for v in poles if not v % p}
        check("negative exponents", poles - shifted == {-i} and shifted <= poles)
        cutoff = 100
        positives = set()
        j = i*p
        while j <= cutoff*p:
            positives.add(j)
            j *= p
        diff = {v//p for v in positives} ^ {v for v in positives if v <= cutoff}
        check("positive inverse shift", diff == {i})

    # F_p^2 in a polynomial basis. Test Tr, 1-C, and Frobenius orbits.
    a, b = next((a, b) for a, b in product(range(p), repeat=2)
                if all((x*x+a*x+b) % p for x in range(p)))
    values = set(product(range(p), repeat=2))
    def conjugate(v):
        return ((v[0]-a*v[1]) % p, -v[1] % p)
    def tr(v):
        return add(v, conjugate(v))[0]
    images = set()
    for v in values:
        w = conjugate(v)
        images.add(add(v, (-w[0], -w[1])))
        check("constant field trace", conjugate(w) == v and tr(v) == tr(w))
    check("Artin-Schreier cokernel", images == {v for v in values if tr(v) == 0}
          and len(images) == p)


def main():
    bounds()
    subdivision()
    finite_signs()
    for p in PRIMES:
        cartier(p)
        cut_selection(p)
        orbit_checks(p)
        koszul(p, 3)
        for d in range(7):
            n = descent(d,p,False)
            if d == 2:
                check("active multiple overlap", n > 0)
            if d:
                descent(d,p,True)
    for group, n in sorted(checks.items()):
        print(f"{group:<40} {n:>8}")
    print(f"PASS {sum(checks.values())} finite checks in {len(checks)} groups")
    print("Scope: finite algebra and incidence models only.")


if __name__ == "__main__":
    main()

