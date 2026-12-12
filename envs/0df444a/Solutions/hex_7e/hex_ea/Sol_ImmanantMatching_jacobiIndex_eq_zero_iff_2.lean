-- Prove2me | solution 2 for ImmanantMatching.jacobiIndex_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:54:13.041472+00:00
-- url     : https://prove2.me/submissions/b368ac8c-82a6-4078-aa55-310b742be3e7

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (s : Nat) : jacobiIndex s = 0 ↔ s ≤ 3 := by
  cases s with
  | zero => simp [jacobiIndex]
  | succ s' =>
    unfold jacobiIndex
    simp only []
    constructor
    · intro h
      by_cases hle : s' ≤ 2
      · omega
      · have hs' : s' ≥ 3 := by omega
        have h1 : s' - 1 ≥ 2 := by omega
        have hprod : s' * (s' - 1) ≥ 3 * 2 := Nat.mul_le_mul hs' h1
        omega
    · intro hle
      rcases (show s' = 0 ∨ s' = 1 ∨ s' = 2 by omega) with rfl | rfl | rfl <;> decide
