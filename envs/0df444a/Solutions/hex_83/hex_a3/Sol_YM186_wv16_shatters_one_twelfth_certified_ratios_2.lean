-- Prove2me | solution 2 for YM186.wv16_shatters_one_twelfth_certified_ratios
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:50.875203+00:00
-- url     : https://prove2.me/submissions/779c2873-7007-42d2-8e96-9286cc3106fa

import Mathlib
theorem solution :
    (12 * 83361 > 1000000) ∧
    (850040 < 1000000) ∧
    (12 * 85667 > 1028000) ∧
    (994051 < 1000000) ∧
    (1000000 < 1025995) ∧
    (34436 * 10000 > 13774 * 25000) ∧
    (34436 * 10000 > 10282 * 33490) ∧
    (34436 * 10000 > 10849 * 31741) := by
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
