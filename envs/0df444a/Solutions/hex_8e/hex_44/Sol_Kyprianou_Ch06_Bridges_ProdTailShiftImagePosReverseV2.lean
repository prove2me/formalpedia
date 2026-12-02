-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdTailShiftImagePosReverseV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:20:55.430441+00:00
-- url     : https://prove2.me/submissions/f9191441-80c5-4792-b432-f9a1718a32c0

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) :
    {b : NNReal × E | 0 < b.1} ⊆
      Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} := by
  intro b hb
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
