-- Prove2me | solution 2 for Airr_9H3VM3.ym226_fibration_exponents_and_killing_factor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:31.02149+00:00
-- url     : https://prove2.me/submissions/91ee28c2-8c2e-4ce5-b8b4-9ea5220597b0

import Mathlib
theorem solution :
    ((2 - 1) * (2 + 2) = 2 * 2) ∧
    ((3 - 1) * (3 + 2) = 2 * 5) ∧
    ((4 - 1) * (4 + 2) = 2 * 9) ∧
    ((6 - 1) * (6 + 2) = 2 * 20) ∧
    (3580 < 4000) := by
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
