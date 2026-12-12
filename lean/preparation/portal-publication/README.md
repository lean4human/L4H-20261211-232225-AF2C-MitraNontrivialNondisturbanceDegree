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

## Source attribution

Authors: Arindam Mitra

Location: Page eight, Table One, nondisturbing-pairs row and degree column. Read with Definition Seven and the discussion after Theorem One on page four, and Definition Five on page three. 第八页表一的无扰动对一行及度数一栏。参见第四页定义七与定理一后的讨论，以及第三页定义五。

Arindam Mitra marked the question as unknown in his comparison table. He credits Teiko Heinosaari, Takayuki Miyadera and Mário Ziman for the compatibility degree used in the comparison, and Teiko Heinosaari for the definition of the nondisturbing layer. 米特拉在比较表中将此问题标为未知，并引用海诺萨里、宫寺和齐曼给出的相容性度数，以及海诺萨里给出的无扰动层定义。

Previous manuscript commit: `fafd7c09493bf26f75ce8272af8a0fce6ed50d01`

## 中文题面

设 $A=\{A_x\}_{x\in X}$ 和 $B=\{B_y\}_{y\in Y}$ 是同一非零有限维复希尔伯特空间上的两个 POVM，其结果集 $X$ 和 $Y$ 有限且非空。对两个 POVM 使用同一个非锐参数 $p\in(0,1]$，并定义

$$
A^p_x=pA_x+(1-p)\frac{I}{|X|},
\qquad
B^p_y=pB_y+(1-p)\frac{I}{|Y|}.
$$

是否存在这样一对可观测量，使其保持无扰动的最大参数严格介于零与一之间？具体而言，是否存在这样一对可观测量以及 $t\in(0,1)$，使得 $(A^t,B^t)$ 是无扰动对，并且每个使 $(A^p,B^p)$ 成为无扰动对的 $p\in(0,1]$ 都满足 $p\le t$？
