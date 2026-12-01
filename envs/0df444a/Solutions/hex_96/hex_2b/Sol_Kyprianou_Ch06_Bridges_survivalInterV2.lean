-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalInterV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:17:43.693175+00:00
-- url     : https://prove2.me/submissions/872180c7-1a12-439c-a9f0-581bd2a57296

import Mathlib
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) :
    {w : Omega | (s : WithTop NNReal) < life w} ∩ {w : Omega | (t : WithTop NNReal) < life w} =
    {w : Omega | ((s ⊔ t : NNReal) : WithTop NNReal) < life w} := by
  ext w
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hs, ht⟩
    rcases le_total s t with h | h
    · have hmax : s ⊔ t = t := sup_eq_right.mpr h
      rw [hmax]
      exact ht
    · have hmax : s ⊔ t = s := sup_eq_left.mpr h
      rw [hmax]
      exact hs
  · intro h
    have hs' : (s : WithTop NNReal) ≤ ((s ⊔ t : NNReal) : WithTop NNReal) := by
      exact_mod_cast le_sup_left
    have ht' : (t : WithTop NNReal) ≤ ((s ⊔ t : NNReal) : WithTop NNReal) := by
      exact_mod_cast le_sup_right
    exact ⟨lt_of_le_of_lt hs' h, lt_of_le_of_lt ht' h⟩
