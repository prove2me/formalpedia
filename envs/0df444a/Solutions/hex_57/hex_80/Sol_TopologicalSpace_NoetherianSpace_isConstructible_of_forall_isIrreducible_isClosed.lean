-- Prove2me | solution 1 for TopologicalSpace.NoetherianSpace.isConstructible_of_forall_isIrreducible_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:12.930494+00:00
-- url     : https://prove2.me/submissions/8428078b-b182-4ca6-b08f-46e1117f8e7f

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `TopologicalSpace.NoetherianSpace.isConstructible_of_forall_isIrreducible_isClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

open Topology TopologicalSpace

/-- A criterion for constructibility in a noetherian space -/
theorem _root_.solution
    {X : Type u} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] (E : Set X)
    (h : ∀ Z : Set X, IsIrreducible Z → IsClosed Z →
      (∃ U : Set X, IsOpen U ∧ (U ∩ Z).Nonempty ∧ U ∩ Z ⊆ E) ∨ ¬ Z ⊆ closure (E ∩ Z)) :
    Topology.IsConstructible E := by
  have hopen : ∀ U : Set X, IsOpen U → IsConstructible U := fun U hU =>
    IsRetrocompact.isConstructible hU (fun V _ _ => NoetherianSpace.isCompact _)
  have hclosed : ∀ Y : Set X, IsClosed Y → IsConstructible Y := fun Y hY =>
    isConstructible_compl.mp (hopen _ hY.isOpen_compl)
  suffices key : ∀ Y : Closeds X, IsConstructible (E ∩ (Y : Set X)) by
    simpa using key ⊤
  intro Y
  induction Y using WellFoundedLT.induction with
  | ind Y ih =>
  have ih' : ∀ Y' : Set X, IsClosed Y' → Y' ⊂ (Y : Set X) → IsConstructible (E ∩ Y') :=
    fun Y' hY' hlt => ih ⟨Y', hY'⟩ (SetLike.coe_ssubset_coe.mp hlt)
  by_cases hirr : IsIrreducible (Y : Set X)
  · rcases h Y hirr Y.isClosed with ⟨U, hU, hne, hsub⟩ | hnd
    · have hsplit : E ∩ (Y : Set X) = (U ∩ (Y : Set X)) ∪ (E ∩ ((Y : Set X) \ U)) := by
        ext x
        constructor
        · rintro ⟨hE, hY⟩
          by_cases hx : x ∈ U
          · exact Or.inl ⟨hx, hY⟩
          · exact Or.inr ⟨hE, hY, hx⟩
        · rintro (⟨hx, hY⟩ | ⟨hE, hY, _⟩)
          · exact ⟨hsub ⟨hx, hY⟩, hY⟩
          · exact ⟨hE, hY⟩
      rw [hsplit]
      refine ((hopen U hU).inter (hclosed _ Y.isClosed)).union
        (ih' _ (Y.isClosed.sdiff hU) ⟨Set.sdiff_subset, fun hcontra => ?_⟩)
      obtain ⟨x, hxU, hxY⟩ := hne
      exact (hcontra hxY).2 hxU
    · have hY'sub : closure (E ∩ (Y : Set X)) ⊆ (Y : Set X) :=
        closure_minimal Set.inter_subset_right Y.isClosed
      have heq : E ∩ (Y : Set X) = E ∩ closure (E ∩ (Y : Set X)) := by
        ext x
        constructor
        · rintro ⟨hE, hY⟩
          exact ⟨hE, subset_closure ⟨hE, hY⟩⟩
        · rintro ⟨hE, hc⟩
          exact ⟨hE, hY'sub hc⟩
      rw [heq]
      exact ih' _ isClosed_closure ⟨hY'sub, hnd⟩
  · by_cases hemp : (Y : Set X) = ∅
    · rw [hemp, Set.inter_empty]
      exact IsConstructible.empty
    · have hpre : ¬ IsPreirreducible (Y : Set X) := fun hp =>
        hirr ⟨Set.nonempty_iff_ne_empty.mpr hemp, hp⟩
      rw [isPreirreducible_iff_isClosed_union_isClosed] at hpre
      simp only [not_forall, not_or, exists_prop] at hpre
      obtain ⟨z₁, z₂, hz₁, hz₂, hcov, hn₁, hn₂⟩ := hpre
      have hsplit : E ∩ (Y : Set X) =
          (E ∩ ((Y : Set X) ∩ z₁)) ∪ (E ∩ ((Y : Set X) ∩ z₂)) := by
        ext x
        constructor
        · rintro ⟨hE, hY⟩
          rcases hcov hY with h1 | h2
          · exact Or.inl ⟨hE, hY, h1⟩
          · exact Or.inr ⟨hE, hY, h2⟩
        · rintro (⟨hE, hY, _⟩ | ⟨hE, hY, _⟩) <;> exact ⟨hE, hY⟩
      rw [hsplit]
      exact (ih' _ (Y.isClosed.inter hz₁)
          ⟨Set.inter_subset_left, fun hc => hn₁ (fun x hx => (hc hx).2)⟩).union
        (ih' _ (Y.isClosed.inter hz₂)
          ⟨Set.inter_subset_left, fun hc => hn₂ (fun x hx => (hc hx).2)⟩)

end
