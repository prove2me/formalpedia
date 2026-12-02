-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdTailShiftImagePosEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:22:36.815383+00:00
-- url     : https://prove2.me/submissions/e50221e1-988e-4500-8e88-6f76ff6e5b3a

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} =
      {b : NNReal × E | 0 < b.1} := by
  apply Set.Subset.antisymm
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := hb
    simp only [Set.mem_ofPred_eq] at ha ⊢
    show 0 < a.1 - s
    exact tsub_pos_of_lt ha
  · intro b hb
    simp only [Set.mem_ofPred_eq] at hb
    refine ⟨(b.1 + s, b.2), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      show s < b.1 + s
      calc s = s + 0 := by simp
        _ < s + b.1 := by gcongr
        _ = b.1 + s := by rw [add_comm]
    · simp only
      have hsub : b.1 + s - s = b.1 := by simp
      simp [hsub]
