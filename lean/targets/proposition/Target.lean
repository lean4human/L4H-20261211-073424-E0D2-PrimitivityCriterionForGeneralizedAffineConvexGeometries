import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ) (P Q : Set (Fin d → ℝ)),
    P.Finite → Q.Finite → P.Nonempty → Disjoint P (convexHull ℝ Q) →
    let V := Fin d → ℝ
    let closedIn : Set V → Prop := fun G =>
      P ∩ convexHull ℝ (G ∪ Q) = G
    let shrinkable : Set V → Prop := fun S =>
      S ⊆ P ∧ S ≠ P ∧ (∃ a ∈ S, ∃ b ∈ S, a ≠ b) ∧
        (∀ G : Set V, closedIn G → G ∩ S ≠ S → closedIn (G \ S)) ∧
        (∀ G H : Set V, closedIn G → closedIn H → (G ∩ S).Nonempty →
          closedIn (G \ S) → closedIn ((G \ S) ∪ (H ∩ S)))
    let support : V → Set V → Prop := fun r C =>
      r ∈ P ∧ C ⊆ P \ {r} ∧ r ∈ convexHull ℝ (C ∪ Q) ∧
        (∀ D : Set V, D ⊂ C → r ∉ convexHull ℝ (D ∪ Q))
    let respectsRules : Set V → Prop := fun S =>
      (∀ (r s c : V) (C : Set V), support r C → r ∈ S → s ∈ C → s ∈ S →
        c ∈ C → c ∈ S) ∧
      (∀ (r t c : V) (C : Set V), support r C → r ∈ S → t ∈ S →
        t ∉ convexHull ℝ (C ∪ Q) → c ∈ C → c ∈ S) ∧
      (∀ (r s t : V) (C : Set V), support r C → s ∈ C → s ∈ S → t ∈ S →
        r ∉ convexHull ℝ (((C \ {s}) ∪ {t}) ∪ Q) → r ∈ S)
    let pairHull : V → V → Set V := fun a b =>
      {x : V | ∀ S : Set V, S ⊆ P → a ∈ S → b ∈ S → respectsRules S → x ∈ S}
    (¬ (∃ S : Set V, shrinkable S)) ↔
      ∀ a ∈ P, ∀ b ∈ P, a ≠ b → pairHull a b = P
