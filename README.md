# Quadratic transport expansions for free and finite free sums

[Research manuscript](freeprofile.pdf) · [LaTeX](freeprofile.tex) · [Lean supplement](ExteriorCount.lean) · [Check record](verification.txt)

A small amount of mass can travel past the semicircle edge. Its contribution to quadratic transport can be as large as the entire linear response. Theorems 1 and 2 give a uniform approximation by adding these two contributions. The input laws can have unbounded support.

## Results

Let $\sigma$ be the variance-one semicircle, and let $0\le a_j\le p<1$ with $\sum a_j^2=1$. Use increasing quantiles and put $d_j=Q_{\mu_j}-a_jQ_\sigma$ and $\varepsilon^2=\sum_j\|d_j\|_2^2$. For small $\varepsilon$ the free sum satisfies

$$
 Q_{\boxplus_j\mu_j}=Q_\sigma+\sum_j P_{a_j}d_j+Q_\nu+E,
 \qquad \|E\|_2\le C_p\varepsilon^2,\qquad
 \|E\|_\infty\le C_p\varepsilon .
$$

* $P_a$ multiplies the Chebyshev mode $U_k(Q_\sigma/2)$ by $a^k$ for $k\ge 0$. In particular $P_0$ retains the mean.
* For $|s|\le 1+a^2$ put $\Gamma_a(s)=0$. Otherwise let $v>1$ solve $|s|=v+a^2/v$ and put $\Gamma_a(s)=\operatorname{sgn}(s)(v+1/v-2)$. Pool the nonzero displacements from $(\Gamma_{a_j})_\#\mu_j$ and put the remaining probability at zero to obtain $\nu$.
* The estimates are uniform in the number of terms. The paper also treats countable sums with convergent series of means. For each fixed finite tuple the error powers in every $L^r$ are sharp. The squared transport cost splits into the squared norm of the linear term and $\sum_j\int\Gamma_{a_j}^2\,d\mu_j$ up to $O_p(\varepsilon^3)$.
* The analogous estimates hold for the **entire ordered root vector** in every finite degree $n\ge3$, in normalized counting norms. Reference blocks are multiples of the zeros of the probabilists' Hermite polynomial divided by $\sqrt n$. Input entries may be repeated, relabeled or unbounded. The finite theorem also bounds the root counts beyond either edge.
* For fixed reference scales the free quantile map admits a relative Fréchet differential under support constraints $[-K_j,K_j]$, $K_j\ge2a_j$, exactly when every $K_j\le 1+a_j^2$. Theorem 7 gives the sharp local ratio for weighted sums of copies of the same standardized law.

## Contraction radius

For normalized finite free self-addition, let $\delta_n(q)$ denote the supremal radius of a ball about the **unscaled** Hermite zero vector on which the distance to that vector contracts by a factor at most $q$. Inputs are increasing, simple, centered and have squared norm $n(n-1)$. For each fixed $1/\sqrt2<q<1$, Theorem 8 and Corollary 9 give

$$
 \delta_n(q)=\sqrt n\,(t_q+t_q^{-1}-2)+O_q(1),
 \qquad t_q=\frac{\sqrt2-\sqrt q}{1-\sqrt q}.
$$

The endpoint $q=1/\sqrt2$ is outside this inversion. The radius addresses [Shmalo's first open problem](https://github.com/yspennstate/uniform-root-bounds-in-the-finite-free-central-limit-theorem/blob/1cde7a20438a701cb523aea041d05e176fc99e49/uniform-root-bounds-in-the-finite-free-central-limit-theorem.tex#L597-L603) and specifies the neighborhood in [Hashemi–Hyun, Question 8.5](https://arxiv.org/pdf/2609.10367v1#page=38). The entrance-time bound for a prescribed radius is due to [Shmalo, Theorem 5](https://doi.org/10.5281/zenodo.25533307). Combining it with the radius gives $2\log_2 n+O_q(1)$ steps.

## How the argument works

1. A logarithmic symbol estimate gives uniform complex perturbation bounds for the Hermite roots. Symmetry within input blocks gives bounds for derivatives in distinct coordinates.
2. Reset each large change to its reference value and mark that site. At an exterior test point expand the polynomial in the marked changes and estimate the terms that involve several sites. A positivity argument and one-coordinate interlacing convert signs into counts.
3. Match the exterior ranks using these counts. A squared-gap estimate controls the remaining ranks. Approximation by empirical quantiles then gives the theorem for free convolution.

The paper discusses previous linearizations, infinitesimal laws and isolated outlier locations, including [Anshelevich](https://arxiv.org/abs/math/9810047), [Belinschi et al.](https://arxiv.org/abs/1412.4916) and [Arizmendi–Perales–Vazquez-Becerra](https://arxiv.org/abs/2505.01705v2). Passage to laws uses [Fujie](https://arxiv.org/abs/2505.15575). The question studied here is uniform norm accuracy for ordered vectors and quantiles when the perturbations themselves vary.

## Reproduction and scope

The analytic arguments are written proofs. [ExteriorCount.lean](ExteriorCount.lean) covers the **discrete part of Section 7**. It proves positivity for the partition recursion and derives the root-count bracket from the weighted site bound, product formula and interlacing hypotheses. It assumes these hypotheses. It does not certify the analytic inequalities, their application to the polynomial, the quantile limits or the full theorems.

For the local module use Lean 4.36.0 and the following mathlib revision. With Git, elan and the toolchain available, run from this directory on Linux.

```bash
git clone https://github.com/leanprover-community/mathlib4.git mathlib
git -C mathlib checkout fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(cd mathlib && lake exe cache get)
bash verify.sh "$PWD/mathlib"
```

The script also accepts a Lean project containing that checkout under `.lake/packages/mathlib`. Optional replay uses a built [Lean4Lean checkout](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436), `leanexport` (format 3.1.0), `leanchecker` and `nanoda_bin` 0.4.17 on the search path.

```bash
LEAN4LEAN_DIR="$PWD/lean4lean" EXPORT=1 bash verify.sh "$PWD/mathlib"
```

[check_transport.py](check_transport.py) checks exact rational identities and interlacing counts, then exercises six full-vector cases in each of three degrees. It uses high precision for the polynomial roots and floating point for the linear approximation. The experiment thresholds are data checks only. The local run used Python 3.11, NumPy 2.4.4 and mpmath 1.3.0.

```bash
OPENBLAS_NUM_THREADS=1 python3 -B check_transport.py
tectonic freeprofile.tex
```

Run `sha256sum -c SHA256SUMS` on the original checkout before rebuilding. PDF bytes may depend on the local TeX installation.

## Status

Anonymous research draft, 27 December 2026. AI assisted with the mathematics, writing, literature search and checks. The manuscript has not undergone external peer review. A literature search cannot establish historical priority.
