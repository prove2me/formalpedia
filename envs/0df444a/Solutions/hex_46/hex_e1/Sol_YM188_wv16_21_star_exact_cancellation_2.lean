-- Prove2me | solution 2 for YM188.wv16_21_star_exact_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:37.36093+00:00
-- url     : https://prove2.me/submissions/69cc9095-d3b6-48ea-af48-9b6ef6838f44

import Mathlib
theorem solution (cs cd : Nat) :
    ((3 * cs + 25 * cd) + (7 * cs + 3 * cd) = 6 * cs + (4 * cs + 28 * cd)) ∧
    ((4 * cs + 28 * cd + 56 * cd) + (4 * cs + 28 * cd) = 8 * cs + 112 * cd) := by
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
