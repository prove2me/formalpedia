-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdPriorShiftImageZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:31:28.10709+00:00
-- url     : https://prove2.me/submissions/afb821e0-e72b-4ddc-868c-392e42cea8f1

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | a.1 ≤ s} ⊆
      {b : NNReal × E | b.1 = 0} := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := hb
  simp only [Set.mem_ofPred_eq] at ha
  simp only [Set.mem_ofPred_eq]
  exact tsub_eq_zero_of_le ha
