import SupportSufficiency

namespace AffineShrink

open Set

def RespectsRules {α : Type*} (P : Set α) (cl : Set α → Set α) (S : Set α) : Prop :=
  (∀ r s c C, r ∈ P → Support P cl r C → r ∈ S → s ∈ C → s ∈ S → c ∈ C → c ∈ S) ∧
  (∀ r t c C, r ∈ P → Support P cl r C → r ∈ S → t ∈ S → t ∉ cl C → c ∈ C → c ∈ S) ∧
  (∀ r s t C, r ∈ P → Support P cl r C → s ∈ C → s ∈ S → t ∈ S →
    r ∉ cl ((C \ {s}) ∪ {t}) → r ∈ S)

theorem respectsRules_iff_criterion {α : Type*} {P S : Set α} {cl : Set α → Set α} :
    RespectsRules P cl S ↔ Criterion P cl S := by
  classical
  constructor
  · intro h r C hr hC
    constructor
    · intro hrS
      by_cases hCS : C ⊆ S
      · exact Or.inl hCS
      · right
        refine ⟨Set.disjoint_left.mpr ?_,?_⟩
        · intro s hs hsS
          exact hCS (fun c hc => h.1 r s c C hr hC hrS hs hsS hc)
        · intro t ht
          by_contra hn
          exact hCS (fun c hc => h.2.1 r t c C hr hC hrS ht hn hc)
    · intro hrS hnon
      obtain ⟨s,hs,hsS⟩ := hnon
      have hswap (t : α) (ht : t∈S) : r ∈ cl ((C \ {s}) ∪ {t}) := by
        by_contra hn
        exact hrS (h.2.2 r s t C hr hC hs hsS ht hn)
      refine ⟨s,?_,hswap⟩
      apply Subset.antisymm _ (singleton_subset_iff.mpr (show s ∈ C ∩ S from ⟨hs,hsS⟩))
      intro t ht
      by_contra hts
      have ht' : t ∈ C \ {s} := ⟨ht.1,hts⟩
      have hEq : (C \ {s}) ∪ {t} = C \ {s} :=
        union_eq_left.mpr (singleton_subset_iff.mpr ht')
      have hNe : C \ {s} ≠ C := fun H => (H.symm ▸ hs : s ∈ C \ {s}).2 rfl
      have H := hswap t ht.2
      rw [hEq] at H
      exact hC.2.2 _ sdiff_subset hNe H
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro r s c C hr hC hrS hs hsS hc
      rcases (h r C hr hC).1 hrS with hCS | ⟨hd,_⟩
      · exact hCS hc
      · exact False.elim (Set.disjoint_left.mp hd hs hsS)
    · intro r t c C hr hC hrS ht htspan hc
      rcases (h r C hr hC).1 hrS with hCS | ⟨_,hspan⟩
      · exact hCS hc
      · exact False.elim (htspan (hspan ht))
    · intro r s t C hr hC hs hsS ht hnot
      by_contra hn
      obtain ⟨u,hu,hswap⟩ := (h r C hr hC).2 hn ⟨s,hs,hsS⟩
      have hsu : s=u := mem_singleton_iff.mp (hu ▸ (show s∈C∩S from ⟨hs,hsS⟩))
      subst u
      exact hnot (hswap t ht)

def pairHull {α : Type*} (P : Set α) (cl : Set α → Set α) (a b : α) : Set α :=
  {x | ∀ S, S ⊆ P → a∈S → b∈S → RespectsRules P cl S → x∈S}

theorem pairHull_respectsRules {α : Type*} (P : Set α) (cl : Set α → Set α) (a b : α) :
    RespectsRules P cl (pairHull P cl a b) := by
  refine ⟨?_,?_,?_⟩
  · intro r s c C hr hC hrH hs hsH hc T hTP ha hb hT
    exact hT.1 r s c C hr hC (hrH T hTP ha hb hT) hs (hsH T hTP ha hb hT) hc
  · intro r t c C hr hC hrH htH hn hc T hTP ha hb hT
    exact hT.2.1 r t c C hr hC (hrH T hTP ha hb hT) (htH T hTP ha hb hT) hn hc
  · intro r s t C hr hC hs hsH htH hn T hTP ha hb hT
    exact hT.2.2 r s t C hr hC hs (hsH T hTP ha hb hT) (htH T hTP ha hb hT) hn

theorem pairHull_subset {α : Type*} {P : Set α} {cl : Set α → Set α} {a b : α}
    (ha : a∈P) (hb : b∈P) : pairHull P cl a b ⊆ P := by
  have hp : RespectsRules P cl P := by
    refine ⟨?_,?_,?_⟩
    · intro r s c C hr hC _ _ _ hc
      exact (hC.1 hc).1
    · intro r t c C hr hC _ _ _ hc
      exact (hC.1 hc).1
    · intro r s t C hr _ _ _ _ _
      exact hr
  intro x hx
  exact hx P Subset.rfl ha hb hp

theorem primitive_iff_pairHull {α : Type*} {P : Set α} {cl : Set α → Set α}
    (hP : P.Finite) (extensive : ∀ A ⊆ P, A ⊆ cl A) (within : ∀ A, cl A ⊆ P)
    (mono : Monotone cl) (idem : ∀ A, Closed cl (cl A)) (hempty : cl ∅=∅)
    (extreme : ∀ A ⊆ P, ∀ c ∈ A, c ∉ cl (A \ {c}) → c ∉ cl (cl A \ {c})) :
    (¬∃ S : Set α, S ⊆ P ∧ S ≠ P ∧ (∃ a∈S, ∃ b∈S, a≠b) ∧ Shrinkable cl S) ↔
      ∀ a∈P, ∀ b∈P, a≠b → pairHull P cl a b = P := by
  classical
  constructor
  · intro h a ha b hb hab
    by_contra hne
    let S := pairHull P cl a b
    have hs : S ⊆ P := pairHull_subset ha hb
    have haS : a∈S := fun _ _ H _ _ => H
    have hbS : b∈S := fun _ _ _ H _ => H
    have hRules := pairHull_respectsRules P cl a b
    have hShrink := shrinkable_of_criterion hP extensive within mono hempty
      (respectsRules_iff_criterion.mp hRules)
    exact h ⟨S,hs,hne,⟨a,haS,b,hbS,hab⟩,hShrink⟩
  · intro h ⟨S,hS,hne,⟨a,ha,b,hb,hab⟩,hShrink⟩
    have heq := h a (hS ha) b (hS hb) hab
    have hRules := respectsRules_iff_criterion.mpr
      (criterion_of_shrinkable extensive within mono idem extreme hS hShrink)
    have hh : pairHull P cl a b ⊆ S := fun _ hx => hx S hS ha hb hRules
    rw [heq] at hh
    exact hne (hS.antisymm hh)

end AffineShrink
