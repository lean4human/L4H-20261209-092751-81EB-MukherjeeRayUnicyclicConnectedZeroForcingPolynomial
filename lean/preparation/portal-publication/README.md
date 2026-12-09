# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The connected zero forcing polynomial of a unicyclic graph

## Original statement

    Determine the connected zero forcing polynomial $Z_C^G(x)$ of a finite unicyclic graph $G$. Its coefficient at every degree $k\in\mathbb{N}$ counts the $k$-element vertex sets $S$ that induce a connected subgraph and eventually color all of $G$ by the zero forcing rule.
    
    Prove the following formula. Delete the cycle edges and root each resulting tree at its cycle vertex. Let $C(w)$ be the children of $w$, and let $P(w)\subseteq C(w)$ be the children whose rooted subtrees are paths with the child at one end, including a single vertex. Define the two polynomials from the leaves upwards by
    $$
    F_w^0=x\prod_{u\in C(w)}F_u,\qquad
    F_w^1=x\sum_{v\in P(w)}\prod_{u\in C(w)\setminus\{v\}}F_u,\qquad
    F_w=F_w^0+F_w^1.
    $$
    For the term selecting the entire cycle, multiply $F_w$ over all cycle vertices. For each distinct proper arc of at least two consecutive cycle vertices, require that every omitted cycle vertex have a rooted path as its attached tree. For that arc, sum over the two endpoint flags $a,b\in\{0,1\}$. Read the gap in order from one selected endpoint, through all omitted cycle vertices, to the other selected endpoint. A selected endpoint is blocked when its flag is $1$, and an omitted vertex is blocked when it has a child. Retain a flag pair when every two blocked positions are at distance at most one in this linear order. Its term is the product of $F_w$ over the selected interior vertices of the arc, with factors $F_{w_1}^a$ and $F_{w_2}^b$ at the two selected endpoints $w_1,w_2$. The sum of all retained terms and the entire-cycle term is $Z_C^G(x)$.

## Source or original work

    Sanjay Mukherjee and Papi Ray, On the connected zero forcing polynomial of finite trees, arXiv:2611.10985v1 (2026). §5, Problem 5.2, first sentence, printed and PDF p. 21. The coloring rule and the connected zero forcing sets are defined in §1, pp. 1–2, and the polynomial and its coefficients are specified in §2, pp. 3–4.

## Definitions and assumptions

    The graphs are finite, undirected and simple. A unicyclic graph is connected and has exactly one undirected simple cycle. Use any traversal of that cycle, starting at any cycle vertex and moving once around in either direction. Starting from $S$, a colored vertex with exactly one uncolored neighbor may color that neighbor.
