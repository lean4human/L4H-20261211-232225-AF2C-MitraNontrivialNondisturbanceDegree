# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can uniform noise yield a nontrivial nondisturbance degree?

## Original statement

    Let $A=\{A_x\}_{x\in X}$ and $B=\{B_y\}_{y\in Y}$ be POVMs on the same nonzero finite-dimensional complex Hilbert space, with finite nonempty outcome sets $X$ and $Y$. Use the same unsharpness parameter $p\in(0,1]$ for both POVMs and set
    
    $$
    A^p_x=pA_x+(1-p)\frac{I}{|X|},
    \qquad
    B^p_y=pB_y+(1-p)\frac{I}{|Y|}.
    $$
    
    Does there exist such a pair with a greatest nondisturbing parameter strictly between zero and one? More precisely, is there a pair and a parameter $t\in(0,1)$ for which $(A^t,B^t)$ is nondisturbing and every $p\in(0,1]$ for which $(A^p,B^p)$ is nondisturbing satisfies $p\le t$?

## Source or original work

    Arindam Mitra, Layers of classicality in the compatibility of measurements, Physical Review A, 2021. Page eight, Table One, nondisturbing-pairs row and degree column. Read with Definition Seven and the discussion after Theorem One on page four, and Definition Five on page three.

## Definitions and assumptions

    A POVM is a family of positive semidefinite effects whose sum is the identity $I$. For POVMs $C=\{C_x\}_{x\in U}$ and $D=\{D_y\}_{y\in V}$, measuring $C$ without disturbing $D$ means that there exists an instrument $\{\mathcal I_x\}_{x\in U}$ on the common space. Its branches are completely positive and their sum $\mathcal I^{\mathrm{tot}}$ is trace preserving. For every density operator $\rho$, every $x\in U$, and every $y\in V$, it satisfies
    
    $$
    \operatorname{tr}\bigl(\mathcal I_x(\rho)\bigr)=\operatorname{tr}(\rho C_x),
    \qquad
    \operatorname{tr}\bigl(\mathcal I^{\mathrm{tot}}(\rho)D_y\bigr)=\operatorname{tr}(\rho D_y).
    $$
    
    The pair $(C,D)$ is nondisturbing if either $C$ can be measured without disturbing $D$ or $D$ can be measured without disturbing $C$.
