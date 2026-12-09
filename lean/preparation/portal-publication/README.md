# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Rognone–Nicosia conjecture on square clusters maximizing mean exit time

## Original statement

    For an integer $m\ge 1$, let $Q_m=\{0,\ldots,m-1\}^2$. Is it true that every connected cluster $C$ in the square lattice with $|C|=m^2$ satisfies
    
    $$
    \tau(C)\le \tau(Q_m)
    $$
    
    for every such $m$?

## Source or original work

    Silvia Rognone and Vincenzo Nicosia, Clusters in randomly-coloured spatial networks, arXiv:2308.07880v1 (15 August 2023). The square maximization conjecture appears at the end of p. 13 in § IV.F.

## Definitions and assumptions

    A cluster is a finite set of vertices in $\mathbb{Z}^2$ connected by nearest-neighbour edges. Let $(X_n)_{n\ge 0}$ be the discrete-time walk on $\mathbb{Z}^2$ that moves to each of its four nearest neighbours with probability $1/4$. For a start at $p\in C$, write $\mathbb{E}_p$ for expectation and set $T_C=\inf\{n\ge 0:X_n\notin C\}$. The mean first exit time is $\tau(C)=|C|^{-1}\sum_{p\in C}\mathbb{E}_p[T_C]$.
