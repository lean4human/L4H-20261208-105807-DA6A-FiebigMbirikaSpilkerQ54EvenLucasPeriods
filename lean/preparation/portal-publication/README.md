# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fiebig–Mbirika–Spilker Question 5.4 on the unique exception to equal Lucas periods for even parameters and moduli

## Original statement

    Fix $q=1$. Let $U=(U_n)_{n\ge 0}$ and $V=(V_n)_{n\ge 0}$ be the Lucas sequences given by $U_0=0$, $U_1=1$, $V_0=2$, $V_1=p$, and $S_{n+2}=pS_{n+1}-S_n$ for $S=U,V$. For either sequence let $\pi_S(m)$ be the least positive integer $r$ such that $S_r\equiv S_0$ and $S_{r+1}\equiv S_1\pmod m$. Let $e_V(m)$ be the least positive integer $r$ with $V_r\equiv 0\pmod m$, when such an index exists.
    
    When $p$ and $m$ are both even and $m>2$, is it true that, whenever $e_V(m)$ exists,
    $$
    \pi_U(m)=\pi_V(m)
    \quad\Longleftrightarrow\quad
    \neg\bigl(m=4\ \land\ p\equiv 0\pmod 4\bigr)?
    $$
    In the exceptional case $m=4$ and $p\equiv 0\pmod 4$, the question records the exact values $e_V(4)=1$, $\pi_U(4)=4$ and $\pi_V(4)=2$. The formal target includes this exceptional calculation.

## Source or original work

    Morgan Fiebig, aBa Mbirika, and Jürgen Spilker. Period patterns, entry points, and orders in the Lucas sequences: theory and applications. arXiv:2408.14632v2 (25 December 2024). §5, Question 5.4, p. 32 (printed and PDF page), in arXiv:2408.14632v2. The question extends Corollary 3.13 (p. 17). Definitions 2.1, 2.7 and 2.9 and Convention 2.2 specify the sequences, statistics and domain (pp. 4 and 6).

## Definitions and assumptions

    The parameter $p$ is an even integer and $m$ is an even integer greater than $2$. Under the paper's nondegeneracy convention, $p\notin\{0,2,-2\}$ in this even, $q=1$ setting. The existence hypothesis for the period criterion means that some positive-index term $V_r$ is divisible by $m$.
