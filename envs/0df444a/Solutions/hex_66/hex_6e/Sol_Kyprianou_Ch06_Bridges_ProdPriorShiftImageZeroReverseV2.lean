-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdPriorShiftImageZeroReverseV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:35:17.548787+00:00
-- url     : https://prove2.me/submissions/328e37b6-acd9-403a-9c7f-f65cbcc4a70a

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) :
    {b : NNReal × E | b.1 = 0} ⊆
      Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | a.1 ≤ s} := by
  intro b hb
  simp only [Set.mem_ofPred_eq] at hb
  refine ⟨(s, b.2), ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    exact le_rfl
  · simp only
    have h : s - s = (0 : NNReal) := by simp
    simp only [h]
    apply Prod.ext
    · simp [hb]
    · rfl
