# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Foucart and Liao’s question on subspace membership of the Chebyshev center

## Original statement

    For full recovery with $Q=\operatorname{Id}_H$, does the Chebyshev center of $C$ always belong to $V+\operatorname{ran}(\Lambda^*)$, where $\Lambda^*$ is the Hilbert space adjoint? In other words, for every choice of the parameters above and every $c\in H$ satisfying
    $$
    \sup_{f\in C}\|f-c\|_H\le\sup_{f\in C}\|f-z\|_H\qquad\text{for every }z\in H,
    $$
    must there exist $v\in H$ and $w\in\mathbb R^m$ with $Pv=0$ and $c=v+\Lambda^*w$?

## Source or original work

    Simon Foucart and Chunyang Liao, S-Procedure Relaxation: a Case of Exactness Involving Chebyshev Centers. Section Five, Some Open Questions, Question One, page thirteen of the first arXiv version.

## Definitions and assumptions

    Let $H$ be a real Hilbert space of arbitrary dimension and let $m$ be a natural number. Let $P\colon H\to H$ and $\Lambda\colon H\to\mathbb R^m$ be bounded linear maps, let $y\in\mathbb R^m$, and let $\varepsilon>0$. Use the Euclidean norm on $\mathbb R^m$. Set $V=\ker P$ and define
    $$
    C=\{f\in H:\|Pf\|_H\le\varepsilon,\ \|y-\Lambda f\|_2\le\varepsilon\}.
    $$
    Assume that $C$ is nonempty and bounded.
