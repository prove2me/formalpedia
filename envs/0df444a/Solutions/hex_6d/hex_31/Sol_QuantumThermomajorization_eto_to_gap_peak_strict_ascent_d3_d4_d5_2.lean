-- Prove2me | solution 2 for QuantumThermomajorization.eto_to_gap_peak_strict_ascent_d3_d4_d5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:50.817062+00:00
-- url     : https://prove2.me/submissions/797a4466-2c23-4623-9aa8-31cd35d85646

import Mathlib
theorem solution :
    -- d = 3 peak: 2*(1/2)^2 = 1/2
    -- d = 4 peak: 2*(2/3)^3 = 16/27
    -- d = 5 peak: 2*(3/4)^4 = 81/128
    (2 * 1 * 27 < 16 * 4) ∧
    (16 * 128 < 81 * 27) ∧
    (2 * (2 * 2 * 2) = 16) ∧
    (2 * (3 * 3 * 3 * 3) = 162) ∧
    (2 * 81 = 162) := by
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
