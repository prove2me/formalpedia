-- Prove2me | solution 3 for QuantumAllostery.T12_p2_qmin_range_strict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:52.045225+00:00
-- url     : https://prove2.me/submissions/b3e6957a-0f73-4cf1-b667-19e9086d0eb7

import Mathlib
theorem solution (R : Int) (hR : 0 < R) :
    2 * (1 + 2 * R) < 4 * (1 + R) ∧ 4 * (1 + R) < 4 * (1 + 2 * R) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
