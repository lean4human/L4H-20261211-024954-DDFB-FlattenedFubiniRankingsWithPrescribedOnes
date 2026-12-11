# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting flattened Fubini rankings with exactly a given number of ones

## Original statement

    Barrese, Elder, Harris, and Simpson ask in Section 6, item (8), “How many Fubini rankings with exactly j ones exist under the various flattened definitions?”
    
    For a positive integer $n$, a Fubini ranking is a tuple $r=(r_1,\ldots,r_n)\in\{1,\ldots,n\}^n$ satisfying
    $$
    r_i=1+\#\{k\in\{1,\ldots,n\}:r_k<r_i\}
    $$
    at every position. Thus tied competitors occupy the rank of the first position in their tied group after sorting. Write $S$ for the strict comparison $<$ and $W$ for the weak comparison $\le$. For $R\in\{S,W\}$, split the tuple into maximal contiguous runs using comparison $R$ between adjacent entries. For $L\in\{S,W\}$, require the first entries of successive runs to satisfy comparison $L$. Let $C_{R,L}(n,j)$ count the rankings with these properties and exactly $j$ entries equal to $1$.
    
    Determine $C_{R,L}(n,j)$ for all four pairs $(R,L)$. The target asserts $C_{R,L}(n,0)=0$ and $C_{R,L}(n,j)=0$ when $j>n$. For $1\le j\le n$, set $d=n-j$. The coefficient formula to establish is
    
    $$
    C_{R,L}(n,j)=[x^d]\sum_{m=0}^{d}\sum_{t=0}^{m}
    (-1)^{m-t}\binom{m}{t}K_{R,L}(t,j;x).
    $$
    
    Write $q=1+x$ and $p=(1-x)^{-1}$. The four products are
    
    $$
    \begin{array}{c|l}
    (R,L) & K_{R,L}(t,j;x)\\ \hline
    (S,S) & \mathbf{1}_{j=1}\displaystyle\prod_{i=0}^{t-1}(1+xq^{i+1})\\[4pt]
    (S,W) & q^{(j-1)t}\displaystyle\prod_{i=0}^{t-1}(1-xq^i)^{-1}\\[4pt]
    (W,S) & p^t\displaystyle\prod_{i=0}^{t-1}\bigl(1+xp(p^i-1)\bigr)\\[4pt]
    (W,W) & p^{jt}\displaystyle\prod_{i=0}^{t-1}\bigl(1-xp(p^i-1)\bigr)^{-1}
    \end{array}
    $$

## Source or original work

    Kenny Barrese, Jennifer Elder, Pamela E. Harris, and Anthony Simpson, Enumerating flat Fubini rankings, The Art of Discrete and Applied Mathematics, accepted manuscript (2026), DOI 10.26493/2590-9770.1883.9e1. Section 6, item (8), page 23. Section 1 defines rankings and Section 2 defines the four comparison conventions.

## Definitions and assumptions

    The length satisfies $n\ge 1$, and the multiplicity $j$ is a nonnegative integer. In the coefficient formula $m$ and $t$ count nonminimum labels, so the available alphabet has size $t+1$. The product for $t=0$ is $1$. The bracket $[x^d]$ extracts a coefficient at $x=0$. Lean uses zero-based positions and ranks, with value $0$ representing rank $1$. For each inverse $(1-u)^{-1}$ in the formula, its argument $u$ has constant term zero. Lean uses $\sum_{k=0}^d u^k$ to compute the same coefficient through degree $d$.
