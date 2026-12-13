-- Prove2me | solution 2 for SpectralBraess.krr_global_minimum_at_r4_exact_checks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:30.042084+00:00
-- url     : https://prove2.me/submissions/abf29f85-3ce8-4bc7-b98b-cbb94ab4468e

import Mathlib
theorem solution :
    (26 * 10000 < 510 * 510) ∧
    (509 * 509 < 26 * 10000) ∧
    (33 * 891 * 1000 < 12 * 891 * 891 + 20 * 1000000) ∧
    (6 * 1 * 1 + 10 = 16 * 1) := by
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
