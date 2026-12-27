"""Offline independent checks for the quadratic Hermite transport expansion.

The first two checks use integers and fractions throughout. Full-vector
stress tests use mpmath for the coefficient and root computations and
NumPy for initial guesses and the Hermite eigenbasis. No input files.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, prod, sqrt

import mpmath as mp
import numpy as np
from numpy.linalg import eigvalsh, eigh


def require(ok, *args):
    if not ok:
        raise ArithmeticError(*args)


def monic(x):
    p = [1]
    for t in x:
        p = [p[0]] + [v-t*s for s, v in zip(p, p[1:]+[0])]
    return p


@lru_cache(None)
def coeffs(n):
    f = [factorial(n-k) for k in range(n+1)]
    return [[(f[i]//f[k])*f[k-i] for i in range(k+1)] for k in range(n+1)]


def convolve(lists):
    # Multiply by (n!)^(m-1), positive. Roots and derivative ratios unchanged.
    n = len(lists[0])
    p = monic(lists[0])
    for row in lists[1:]:
        q = monic(row)
        p = [sum(c*p[i]*q[k-i] for i, c in enumerate(rowc))
             for k, rowc in enumerate(coeffs(n))]
    return p


def ev(q, x):
    s = 0
    for c in q:
        s = s*x+c
    return s


def deriv(q):
    n = len(q)-1
    return [(n-k)*q[k] for k in range(n)]


def above(q, a, b=1):
    # Exact count of roots > a/b. Descartes is exact on real-rooted lists.
    n = len(q)-1
    taylor = [sum(q[n-l]*comb(l, k)*a**(l-k)*b**(n-l)
                  for l in range(k, n+1)) for k in range(n+1)]
    sign = [s > 0 for s in taylor if s]
    return sum(s != t for s, t in zip(sign, sign[1:]))


def shifted(rows, changes):
    x = [list(row) for row in rows]
    for j, i, h in changes:
        x[j][i] += h
    return x


def cavity():
    n = 11
    x = [[2*i-n for i in range(n)], [i-5 for i in range(n)],
         [i*i % 11-6 for i in range(n)]]
    q = convolve(x)
    count = 0
    for j in range(len(x)):
        v = [convolve(shifted(x, [(j, i, 1)])) for i in range(n)]
        w = {(i, l):convolve(shifted(x, [(j, i, 1), (j, l, 1)]))
             for i in range(n) for l in range(i)}
        for z in (-19, -3, 7, 23, 901):
            q0 = ev(q,z)
            require(q0 != 0, z)
            m = [1-F(ev(row,z), q0) for row in v]
            G = F(ev(deriv(q),z), n*q0)
            require(sum(m) == n*G, z, "trace")
            A = sum(a*b for a,b in zip(x[j],m))/n
            for i, e in enumerate(x[j]):
                D = F(0)
                for l, r in enumerate(x[j]):
                    if l == i:
                        continue
                    diff = F(ev(w[max(i,l),min(i,l)],z), q0)-1+m[i]+m[l]
                    require(m[i]-m[l] == (e-r)*diff, "symmetry", j,i,l,z)
                    D += (e-r)*(m[i]*m[l]-diff)
                require((1+A-e*G)*m[i] == G-D/n, "marked", i,z)
                count += 1
    print("Exact marked resolvent identity:", count, "cases including repeated entries.")


def indices(mask):
    while mask:
        i = mask & -mask
        yield i
        mask ^= i


def allsubs(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub-1)&mask


def partitions():
    all_count = cert_count = total_rank = pair_count = 0
    for n in (12, 24, 48):
        rows = [[(2*i-n+1)*r//n for i in range(n)] for r in (5, 8, 11)]
        changes = [(0,0,41), (1,n-1,58), (2,n//2,10**6),
                   (0,n//2,-70), (1,n//4,-10**5), (2,n-1,102)]
        full = (1<<len(changes))-1
        polys = {mask:convolve(shifted(rows, [changes[i.bit_length()-1]
                                  for i in indices(mask)])) for mask in range(full+1)}
        for z in (25, 34, 36, 46, 68, 95, 155, 1000, 10**6-3, 10**6+2, 10**8):
            require(above(polys[0],z) == 0, "base")
            q0 = ev(polys[0],z)
            ratios = {S:F(ev(q,z),q0) for S,q in polys.items()}
            counts = {S:above(q,z) for S,q in polys.items()}
            w = {0:F(1)}
            K, b, P = {}, {}, {0:F(1)}
            for S in range(1,full+1):
                i = S & -S
                # Squarefree Taylor coefficients from exact endpoint data.
                w[S] = ratios[S]-1-sum(w[B] for B in allsubs(S) if B != S)
                K[S] = w[S]-sum(K[B]*w[S^B] for B in allsubs(S)
                                 if B & i and B != S)
                den = prod(1+w[t] for t in indices(S))
                require(den != 0, "singular endpoint", n, z, S)
                b[S] = K[S]/den
                P[S] = P[S^i] + sum(b[B]*P[S^B] for B in allsubs(S)
                                      if B & i and B.bit_count() >= 2)
                require(ratios[S] == P[S]*den, "partition identity")
                all_count += 1
                for t in indices(S):
                    d = changes[t.bit_length()-1][2]
                    require(counts[S]-counts[S^t] in (0, 1 if d>0 else -1),
                            "interlacing", n, z, S)
                    pair_count += 1
                site = max(sum(abs(b[B])*(1 << (B.bit_count()-1))
                               for B in allsubs(S) if B & j and B.bit_count() >= 2)
                           for j in indices(S))
                if site <= F(1,2):
                    predicted = sum(1+w[t]<0 for t in indices(S))
                    require(counts[S] == predicted, "sign count", n,z,S)
                    require(all(P[S] >= P[S^t]/2 > 0 for t in indices(S)),
                            "recursion", n,z,S)
                    if S.bit_count() >= 2:
                        cert_count += 1
                        total_rank += predicted
    print("Exact multiaffine partition identities:", all_count,
          "interlacing comparisons", pair_count)
    print("  nontrivial successful site tests", cert_count,
          "total predicted exterior rank", total_rank)
    require(cert_count > 300 and total_rank > 100, "insufficient tests")


@lru_cache(None)
def hermite(n):
    # Initial guesses by diagonalization. Refine by the polynomial recurrence.
    diag = np.sqrt(1-np.arange(1,n)/n)
    lam, U = eigh(np.diag(diag, 1) + np.diag(diag, -1))
    U *= np.sign(U[0,:])[None,:]
    def refine(x):
        v = mp.mpf(float(x))
        for _ in range(6):
            a, b = mp.mpf(1), v
            for j in range(1,n):
                a, b = b, v*b-j*a/n
            v -= b/(n*a)
        return v
    return tuple(refine(x) for x in lam), U.T


def actual(X, start):
    # One change at a time. The old roots are polished before the next update.
    y, q, todo = start
    worst = mp.mpf(0)
    for j,i,t in todo:
        h = t-X[j][i]
        X[j][i] = t
        qnew = convolve(X)
        qprime = deriv(q)
        weights = [-ev(qnew,v)/(h*ev(qprime,v)) for v in y]
        require(min(weights)>0 and abs(sum(weights)-1) < mp.mpf('1e-45'),
                "rank weights", len(q), min(weights), sum(weights))
        w = np.sqrt(np.array(weights, float))
        approx = eigvalsh(np.diag(np.array(y,float))+float(h)*np.outer(w,w))
        dp = deriv(qnew)
        yn = []
        for v in approx:
            r = mp.mpf(float(v))
            for _ in range(7):
                diff = ev(qnew,r)/ev(dp,r)
                r -= diff
                if abs(diff)<mp.mpf('1e-62'):
                    break
            worst = max(worst, abs(ev(qnew,r)/ev(dp,r)))
            yn.append(r)
        require(all(s<t for s,t in zip(yn,yn[1:])), "rank order", j,i,t)
        lo, hi = (y,yn) if h>0 else (yn,y)
        require(all(a<=b for a,b in zip(lo,hi)) and all(a<b for a,b in zip(hi,lo[1:])),
                "strict interlacing",j,i,t)
        y, q = yn, qnew
    require(worst < mp.mpf("1e-48"), "polynomial residual", worst)
    return y,worst


def excursion(a, s):
    if abs(s) <= 1+a*a:
        return 0.
    v = (abs(s)+mp.sqrt(s*s-4*a*a))/2
    return float(mp.sign(s)*(v+1/v-2))


def full(n, scenario):
    mp.mp.dps = 160
    xi,U = hermite(n)
    x = np.array(xi,float)
    if scenario == "merged":
        a = [1/mp.sqrt(2), -1/mp.sqrt(2)]
        s = 3+mp.power(n, mp.mpf(1)/7)
        spikes = [(0,n-1,s), (1,0,-s)]
    elif scenario == "threshold":
        a = [mp.mpf(3)/5, mp.mpf(4)/5]
        spikes = [(0,n-1,a[0]+1/a[0]),(1,n-1,a[1]+1/a[1]+mp.power(n,-mp.mpf(1)/4)),
                  (0,0,-(a[0]+1/a[0])-mp.power(n,-mp.mpf(1)/5))]
    elif scenario == "one_edge":
        a = [mp.mpf(24)/25, mp.mpf(7)/25]
        spikes = [(0,n-1,a[0]+1/a[0]+mp.mpf(1)/n)]
    elif scenario == "labels":
        a = [mp.mpf(2)/7, -mp.mpf(3)/7, mp.mpf(6)/7]
        spikes = [(2,n//2,mp.mpf("4.2")), (1,n-1,mp.mpf("7.3")), (0,0,mp.mpf("-8.4"))]
    elif scenario == "zero":
        a = [1/mp.sqrt(2), 1/mp.sqrt(2), mp.mpf(0)]
        spikes = [(2,0,mp.mpf("1.7")), (2,1,mp.mpf("-2.8"))]
    elif scenario == "many":
        a = [mp.mpf(1)/4]*16
        spikes = [(j,(5*j+1)%n,mp.mpf((-1)**j*6)) for j in range(4)]
    else:
        raise ValueError(scenario)
    spikes = [(j,i,s if a[j]==0 else a[j]*s) for j,i,s in spikes]
    # Affine Hermite background gives the starting output roots exactly.
    alphas = [1+(-1)**j*(j+1)/((31+len(a)**2)*mp.sqrt(n)) for j in range(len(a))]
    betas = [(-1)**(j//2)/(11*mp.sqrt(n)) for j in range(len(a))]
    scale = mp.sqrt(sum((r*t)**2 for r,t in zip(a,alphas)))
    center = sum(r*t for r,t in zip(a,betas))
    y0 = [scale*t+center for t in xi]
    X = [[r*(s*t+b) for t in xi] for r,s,b in zip(a,alphas,betas)]
    y, worst = actual(X, (y0,convolve(X),spikes))
    # Negative reference scales give the same result as reflecting the block.
    dd = [np.array(row,float)-float(r)*x for r,row in zip(a,X)]
    Ad = sum(U @ (float(r)**np.arange(n)*(U.T@d)) for r,d in zip(a,dd))
    u = np.linalg.norm(dd)
    eps = u/sqrt(n)
    excursions = [excursion(r,t) for r,row in zip(a,X) for t in row]
    nonzero = [v for v in excursions if v!=0]
    require(len(nonzero) <= n, "too many excursions")
    O = np.sort(nonzero+[0.]*(n-len(nonzero)))
    output = np.array(y,float)
    E = output-x-Ad-O
    l2 = np.linalg.norm(E)/(u*eps)
    sup = max(abs(E))/eps
    ene = abs(np.linalg.norm(output-x)**2 -np.linalg.norm(Ad)**2 -np.linalg.norm(O)**2)/(u*u*eps)
    # Data checks only. These cutoffs are not asserted as universal constants.
    require(max(l2,sup,ene)<10 and abs(sum(E)+sum(O))<1e-9,
            "profile",scenario,n,l2,sup,ene)
    print(f"  {scenario:9s} n={n:3d}, epsilon={eps:.5g}, l2={l2:.5g}, "
          f"sup={sup:.5g}, energy={ene:.5g}, Newton residual={float(worst):.2e}")


def vectors():
    print("Full ordered vectors, normalized errors by u*epsilon, epsilon, u^2*epsilon:")
    for n in (24, 60, 112):
        for case in ("merged","threshold","one_edge","labels","zero","many"):
            full(n,case)


if __name__ == '__main__':
    cavity()
    partitions()
    vectors()

