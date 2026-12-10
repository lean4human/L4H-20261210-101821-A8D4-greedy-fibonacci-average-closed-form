# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fried’s closed-form conjecture for the greedy Fibonacci-average sequence (OEIS A248982)

## Original statement

    Let $F_0=0$, $F_1=1$, and $F_{j+2}=F_{j+1}+F_j$ for $j\ge 0$. Define the sequence $(a_n)_{n\ge1}$ (OEIS A248982) greedily. At step $n$, choose the smallest positive integer $x$ that has not appeared among $a_1,\ldots,a_{n-1}$ and for which $(a_1+\cdots+a_{n-1}+x)/n$ is a Fibonacci number. Set $a_n=x$.
    
    Fried conjectured that for every integer $n\ge10$,
    $$
    a_n=
    \begin{cases}
    nF_{n/2+3}-(n-1)F_{n/2+2}, & \text{if } n \text{ is even},\\
    F_{(n+1)/2+2}, & \text{if } n \text{ is odd}.
    \end{cases}
    $$

## Source or original work

    Sela Fried, “Proofs of Several Conjectures From the OEIS,” Journal of Integer Sequences 28 (2025), Article 25.4.3. Section 6, “Greedily defined sequences,” printed p. 8 (PDF p. 8). In the paragraph beginning “As mentioned earlier,” the displayed formula gives both parity cases for OEIS A248982 at every index from 10 onward.

## Definitions and assumptions

    Use the exact rational average. The sum of the terms before $a_1$ is $0$.
