# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Universality of special orthogonal brick wall circuits

## Original statement

    Let $B_{a,b}$ be the brick obtained by applying $C_{a,b}$ and then a rotation on each of wires $a$ and $b$. In every circuit, first apply one rotation to each wire. Then apply the following complete layers and the specified remainder. Each sequence is listed in circuit execution order.
    
    - For $n=3$, repeat the layer $B_{0,1},B_{1,2}$ six times. The remainder is $C_{0,1}$ followed by a rotation on wire $0$. There are $d_3=28$ angles.
    - For $n=4$, repeat the layer $B_{0,1},B_{2,3},B_{1,2}$ nineteen times. The remainder is $B_{0,1}$. There are $d_4=120$ angles.
    - For $n=5$, repeat the layer $B_{0,1},B_{2,3},B_{1,2},B_{3,4}$ sixty-one times. The remainder is $B_{0,1}$, then $C_{2,3}$, then a rotation on wire $2$. There are $d_5=496$ angles.
    
    Write $F_n(\theta)$ for the resulting matrix with angle vector $\theta\in\mathbb{R}^{d_n}$. The conjecture asserts that for every $n\in\{3,4,5\}$ and every real $2^n\times 2^n$ matrix $Q$ with $Q^{\mathsf T}Q=I_{2^n}$ and $\det Q=1$, there exists $\theta\in\mathbb{R}^{d_n}$ such that $F_n(\theta)=Q$.

## Source or original work

    David Wierichs, Korbinian Kottmann, and Nathan Killoran, Unitary synthesis with optimal brick wall circuits, preprint of November 20, 2025. The conjecture appears in Section Two, page three, and in Section Six, page nine. Appendix A, pages eleven and twelve, specifies the circuits, with their gate diagrams in Table Three on page twelve.

## Definitions and assumptions

    Label the wires $0,\ldots,n-1$ from top to bottom and index the computational basis by $n$-bit strings. A rotation on a wire acts on its bit by the real matrix
    $$R_Y(t)=\begin{pmatrix}\cos(t/2)&-\sin(t/2)\\\sin(t/2)&\cos(t/2)\end{pmatrix}$$
    and acts as the identity on the other bits. Each rotation occurrence has its own independent real angle. The controlled Z gate $C_{a,b}$ is diagonal in this basis and multiplies a basis vector by $-1$ exactly when both bits on wires $a,b$ are $1$, and by $1$ otherwise. Gates act on column vectors.
