-- Prove2me | solution 3 for QuantumAllostery.T15_allK_ceiling_strictly_below_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:49.604593+00:00
-- url     : https://prove2.me/submissions/713470b0-300c-4435-b02b-6c3439aef407

import Mathlib
theorem solution (s : Int) (_hs : 0 < s) :
    2 * s < 2 * (s + 1) ∧ (2 * 2 : Int) * 3 = 4 * (2 + 1) := by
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
