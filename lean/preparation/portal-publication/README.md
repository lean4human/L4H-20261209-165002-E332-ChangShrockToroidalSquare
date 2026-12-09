# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chang–Shrock conjecture on the degree-(L−1) eigenvalue for toroidal square-lattice strips

## Original statement

    For every integer width $L\ge 2$, let $T_{Z,\mathrm{sq},L,L-1}$ be the degree-$L-1$ Potts transfer matrix for the square-lattice strip with toroidal boundary conditions. With independent indeterminates $q,v$ over $\mathbb{Z}$, prove that there is a nonzero vector $w$ in the degree-$L-1$ state module over $\mathbb{Z}[q,v]$ such that
    
    $$
    T_{Z,\mathrm{sq},L,L-1}w = v^{L-1}(v+q)w.
    $$
    
    The eigenvalue in the paper's Tutte normalization is $x=1+q/v$.

## Source or original work

    Shu-Chiuan Chang and Robert Shrock. Transfer Matrices for the Partition Function of the Potts Model on Toroidal Lattice Strips. arXiv:cond-mat/0506274v1, 13 June 2005. §V.C, p. 32, Eq. (5.18) and the conjecture immediately after it. Eq. (5.21), first line, gives its Potts form.

## Definitions and assumptions

    The slice has sites $1,\ldots,L$ with indices taken modulo $L$. In the degree-$L-1$ basis, the $L-1$ marked blocks carry distinct labels, and all permutations of those labels are included. A basis diagram has either $L$ singleton blocks with one unmarked singleton, or one marked block joining two cyclically adjacent sites and $L-2$ marked singleton blocks.
    
    Let $J_{i,i+1}$ join the blocks meeting sites $i$ and $i+1$. Joining distinct marked blocks gives zero in this degree. Let $D_i$ detach site $i$. Detaching from a marked double block leaves the remaining marked singleton and a new unmarked singleton. Closing an unmarked singleton contributes $q$, and losing a marked block gives zero. The matrix acts on the free module with this basis, using Eq. (2.34) and Eq. (2.35).
    
    $$
    H=\prod_{i=1}^{L}(I+vJ_{i,i+1}),\qquad
    V=\prod_{i=1}^{L}(vI+D_i),\qquad T_{Z,\mathrm{sq},L,L-1}=VH.
    $$
    
    The transverse product includes the bond from $L$ to $1$. At $L=2$ the two parallel transverse bonds are both included.
