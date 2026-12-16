import Target
import AffineClosure
import PrimitivityRules

open Set AffineShrink

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro d P Q hP hQ _ hdis
  let cl := relativeClosure P Q
  have ext : ∀ A ⊆ P, A ⊆ cl A := relative_extensive P Q
  have within : ∀ A, cl A ⊆ P := fun _ => inter_subset_left
  have mono : Monotone cl := relative_mono P Q
  have idem : ∀ A, AffineShrink.Closed cl (cl A) := relative_idem P Q
  have empty : cl ∅=∅ := by
    change P ∩ convexHull ℝ (∅ ∪ Q) = ∅
    rw [empty_union]
    exact disjoint_iff_inter_eq_empty.mp hdis
  have hExt : ∀ A ⊆ P, ∀ c ∈ A, c ∉ cl (A \ {c}) → c ∉ cl (cl A \ {c}) :=
    fun A hA => extreme_of_generator P Q A (hP.subset hA) hQ hA
  let V := Fin d → ℝ
  let support (r : V) (C : Set V) : Prop :=
    r ∈ P ∧ C ⊆ P \ {r} ∧ r ∈ convexHull ℝ (C ∪ Q) ∧
      (∀ D : Set V, D ⊂ C → r ∉ convexHull ℝ (D ∪ Q))
  let respects (S : Set V) : Prop :=
    (∀ (r s c : V) (C : Set V), support r C → r ∈ S → s ∈ C → s ∈ S → c ∈ C → c ∈ S) ∧
    (∀ (r t c : V) (C : Set V), support r C → r ∈ S → t ∈ S →
      t ∉ convexHull ℝ (C ∪ Q) → c ∈ C → c ∈ S) ∧
    (∀ (r s t : V) (C : Set V), support r C → s ∈ C → s ∈ S → t ∈ S →
      r ∉ convexHull ℝ (((C \ {s}) ∪ {t}) ∪ Q) → r ∈ S)
  let hull (a b : V) : Set V :=
    {x | ∀ S : Set V, S ⊆ P → a ∈ S → b ∈ S → respects S → x ∈ S}
  change (¬∃ S : Set V, S ⊆ P ∧ S ≠ P ∧ (∃ a∈S, ∃ b∈S, a≠b) ∧ Shrinkable cl S) ↔
    ∀ a∈P, ∀ b∈P, a≠b → hull a b=P
  rw [primitive_iff_pairHull hP ext within mono idem empty hExt]
  have memcl (x : V) (hx : x∈P) (A : Set V) :
      x ∈ cl A ↔ x ∈ convexHull ℝ (A∪Q) := ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩
  have support_eq (r : V) (C : Set V) : support r C ↔ r∈P ∧ Support P cl r C := by
    unfold support Support
    by_cases hr : r∈P
    · simp only [hr,true_and,memcl r hr,ssubset_iff_subset_ne,and_imp] <;> rfl
    · simp [hr]
  have rules_eq (S : Set V) (hS : S ⊆ P) : respects S ↔ RespectsRules P cl S := by
    constructor
    · intro H
      refine ⟨?_,?_,?_⟩
      · intro r s c C hr hC hrS hs hsS hc
        exact H.1 r s c C ((support_eq r C).2 ⟨hr,hC⟩) hrS hs hsS hc
      · intro r t c C hr hC hrS ht htN hc
        exact H.2.1 r t c C ((support_eq r C).2 ⟨hr,hC⟩) hrS ht
          (fun e => htN ((memcl t (hS ht) C).2 e)) hc
      · intro r s t C hr hC hs hsS ht hn
        exact H.2.2 r s t C ((support_eq r C).2 ⟨hr,hC⟩) hs hsS ht
          (fun e => hn ((memcl r hr _).2 e))
    · intro H
      refine ⟨?_,?_,?_⟩
      · intro r s c C hC hrS hs hsS hc
        obtain ⟨hr,hC⟩ := (support_eq r C).1 hC
        exact H.1 r s c C hr hC hrS hs hsS hc
      · intro r t c C hC hrS ht htN hc
        obtain ⟨hr,hC⟩ := (support_eq r C).1 hC
        exact H.2.1 r t c C hr hC hrS ht (fun e => htN ((memcl t (hS ht) C).1 e)) hc
      · intro r s t C hC hs hsS ht hn
        obtain ⟨hr,hC⟩ := (support_eq r C).1 hC
        exact H.2.2 r s t C hr hC hs hsS ht (fun e => hn ((memcl r hr _).1 e))
  have hull_eq (a b : V) : pairHull P cl a b = hull a b := by
    ext x
    constructor
    · intro hx S hS ha hb hRules
      exact hx S hS ha hb ((rules_eq S hS).1 hRules)
    · intro hx S hS ha hb hRules
      exact hx S hS ha hb ((rules_eq S hS).2 hRules)
  simp only [hull_eq]
