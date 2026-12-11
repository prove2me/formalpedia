-- Prove2me | solution 1 for OV80.binom_gt_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:13:07.391798+00:00
-- url     : https://prove2.me/submissions/45f0a56c-5c04-4e7e-88f8-a3bf92350c95

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80
theorem solution (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [binom]
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [binom]
    rw [ih k (by omega), ih (k + 1) (by omega)]
