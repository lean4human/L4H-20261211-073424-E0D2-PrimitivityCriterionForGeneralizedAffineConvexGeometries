# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Primitivity in Generalized Affine Convex Geometries

## Original statement

    For each \(r\in P\), call \(C\) a minimal support of \(r\) relative to \(Q\) if \(C\subseteq P\setminus\{r\}\), \(r\in\operatorname{conv}_{\mathbb R}(C\cup Q)\), and \(r\notin\operatorname{conv}_{\mathbb R}(D\cup Q)\) for every proper subset \(D\subsetneq C\).
    
    Use the following implications for every \(r\) and every such \(C\). A set \(S\subseteq P\) satisfies \(\{u,v\}\Longrightarrow w\) if containing both \(u\) and \(v\) forces it to contain \(w\).
    
    1. For every \(s,c\in C\), use \(\{r,s\}\Longrightarrow c\).
    2. For every \(t\in P\setminus\operatorname{conv}_{\mathbb R}(C\cup Q)\) and every \(c\in C\), use \(\{r,t\}\Longrightarrow c\).
    3. For every \(s\in C\) and \(t\in P\) with \(r\notin\operatorname{conv}_{\mathbb R}((C\setminus\{s\})\cup\{t\}\cup Q)\), use \(\{s,t\}\Longrightarrow r\).
    
    Write \(H(a,b)\) for the least subset of \(P\) containing \(a,b\) that satisfies all these implications. Prove that the generalized affine convex geometry \((P,\mathcal L)\) is primitive if and only if
    \[
    \forall a,b\in P,\qquad a\ne b\ \Longrightarrow\ H(a,b)=P.
    \]

## Source or original work

    Domenico Cantone, Jean-Paul Doignon, Alfio Giarlotta, and Stephen Watson, Resolutions of Convex Geometries, 2021. Section Six, item seven, second question, printed page twenty-eight of the first arXiv version.

## Definitions and assumptions

    Let \(d\) be any nonnegative integer. Let \(P,Q\subseteq\mathbb R^d\) be finite, with \(P\ne\varnothing\) and \(P\cap\operatorname{conv}_{\mathbb R}(Q)=\varnothing\). The auxiliary set \(Q\) may be empty. The family of closed sets is
    \[
    \mathcal L=\{G\subseteq P:P\cap\operatorname{conv}_{\mathbb R}(G\cup Q)=G\}.
    \]
    In a resolution the ground set is partitioned into nonempty fibers, each with its own convex geometry and indexed by a point of the base convex geometry. A subset is closed precisely when its projection to the base is closed, its intersection with each fiber is closed in that fiber, and it contains the whole fiber over each non-extreme point of its projection. Primitivity means that there is no resolution producing \((P,\mathcal L)\) with at least two base points and at least one fiber of size at least two.
