-- Prove2me | solution 2 for YM181.frontier_ceiling_breaking_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:57.700298+00:00
-- url     : https://prove2.me/submissions/be51de3d-0dfb-41e3-8b35-fefea5e471a8

import Mathlib
theorem solution :
    (29501 < 30920) ∧
    (30983 < 31470) ∧
    (37700 < 12 * 3147) ∧
    (37100 < 12 * 3092) := by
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
