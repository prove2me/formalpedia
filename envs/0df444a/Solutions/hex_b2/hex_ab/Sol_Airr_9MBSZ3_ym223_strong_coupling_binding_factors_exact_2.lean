-- Prove2me | solution 2 for Airr_9MBSZ3.ym223_strong_coupling_binding_factors_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.012514+00:00
-- url     : https://prove2.me/submissions/41e55ab5-957b-49c3-bac8-07ca5e4b672c

import Mathlib
theorem solution :
    -- SU(4) k=2: 2*4^2 / (4*3) = 32/12 = 8/3 > 1
    (32 * 3 = 12 * 8) ∧ (12 < 32) ∧
    -- SU(5) k=2: 5^2 / (5*4) = 25/20 = 5/4 > 1
    (25 * 4 = 20 * 5) ∧ (20 < 25) ∧
    -- SU(6) k=2: 6^2 / (6*5) = 36/30 = 6/5 > 1; k=3: 2*6^3 / (6*5*4) = 432/120 = 18/5 > 1
    (36 * 5 = 30 * 6) ∧ (432 * 5 = 120 * 18) ∧
    -- SU(8) k=4: 2*8^4 / (8*7*6*5) = 8192/1680 = 512/105 > 1
    (8192 * 105 = 1680 * 512) ∧ (1680 < 8192) := by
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
