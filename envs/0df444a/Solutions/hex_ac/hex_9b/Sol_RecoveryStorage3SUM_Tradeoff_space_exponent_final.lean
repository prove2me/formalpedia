-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.space_exponent_final
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:04:26.44119+00:00
-- url     : https://prove2.me/submissions/6a7993b7-5e06-4dd2-be68-cc0bc31aadfd

import Mathlib
set_option autoImplicit false
theorem solution (n ε : ℝ) (hn : 1 ≤ n) (hε : ε ≤ 1) :
    n + n ^ (2 - 2 * ε / 2) ≤ 2 * n ^ (2 - ε) := by
  have h1 : n ^ (2 - 2 * ε / 2) = n ^ (2 - ε) := by congr 1; ring
  have h2 : n ≤ n ^ (2 - ε) := by
    calc n = n ^ (1 : ℝ) := (Real.rpow_one n).symm
      _ ≤ n ^ (2 - ε) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  rw [h1]; linarith
