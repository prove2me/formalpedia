-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.fn_size_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:50:55.456594+00:00
-- url     : https://prove2.me/submissions/c7848eb5-02a7-4b52-9a55-9fc5213e8f7c

import Mathlib

set_option autoImplicit false

theorem solution (p T q : ℝ) (hp : 0 < p) (hT : 0 < T) (hq : 1 / (2 * p) ≤ q) :
    2 * p / Real.sqrt T ≤ Real.sqrt ((2 * p) ^ 3 * q / T) := by
  have h1 : (2 * p) ^ 2 / T ≤ (2 * p) ^ 3 * q / T := by
    apply div_le_div_of_nonneg_right _ hT.le
    have : (2 * p) ^ 3 * (1 / (2 * p)) = (2 * p) ^ 2 := by field_simp
    calc (2 * p) ^ 2 = (2 * p) ^ 3 * (1 / (2 * p)) := this.symm
      _ ≤ (2 * p) ^ 3 * q := by gcongr
  have h2 : Real.sqrt ((2 * p) ^ 2 / T) = 2 * p / Real.sqrt T := by
    rw [Real.sqrt_div' _ hT.le, Real.sqrt_sq (by linarith)]
  rw [← h2]
  exact Real.sqrt_le_sqrt h1
