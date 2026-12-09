# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mane’s Conjecture 6.6 on root-amplitude attainment at negative multiples of k

## Original statement

    Determine whether the equality asserted in the second sentence of Conjecture 6.6 holds for every pair of integers $k\ge 3$ and $s\ge 1$:
    $$
    \zeta_{-sk,k}=s.
    $$
    For $n<0$, the remainder is $r_{n,k}=(|n|+1)\bmod k$. The indices $n=-sk$ with $s\ge 1$ are exactly those with $r_{n,k}=1$. At such an index the proposed upper bound $\lfloor |n|/k\rfloor$ equals $s$.

## Source or original work

    S. R. Mane, Identically vanishing k-generalized Fibonacci polynomials, arXiv:2507.11596v4 (2026). §6, Conjecture 6.6, second sentence, p. 20.

## Definitions and assumptions

    For each $k\ge 3$, define the generalized Fibonacci polynomials $F_{n,k}(x)\in\mathbb Z[x]$ by
    $$
    F_{n,k}(x)=\sum_{j=1}^{k}x^{k-j}F_{n-j,k}(x),\qquad
    F_{1,k}(x)=1,\qquad F_{n,k}(x)=0\quad (-(k-2)\le n\le 0).
    $$
    To evaluate below the initial block, iterate the equivalent backward recurrence
    $$
    F_{n,k}(x)=F_{n+k,k}(x)-\sum_{j=1}^{k-1}x^jF_{n+j,k}(x).
    $$
    
    For a nonzero polynomial with at least one nonzero complex root, $\zeta_{n,k}$ is the maximum of $|z|^k$ over the complex numbers $z\ne 0$ satisfying $F_{n,k}(z)=0$. Set $\zeta_{n,k}=0$ when there are no nonzero complex roots or when $F_{n,k}$ is identically zero.
