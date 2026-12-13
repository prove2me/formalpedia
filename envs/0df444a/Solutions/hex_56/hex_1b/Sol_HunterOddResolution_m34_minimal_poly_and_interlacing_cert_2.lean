-- Prove2me | solution 2 for HunterOddResolution.m34_minimal_poly_and_interlacing_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:51.262921+00:00
-- url     : https://prove2.me/submissions/f563e325-bf81-457d-8fb9-63b1843ec6e7

import Mathlib
theorem solution :
    let a : Int := 892756
    let b : Int := 892757
    let d : Int := 1000000
    a^3 - 15 * a^2 * d + 63 * a * d^2 - 45 * d^3 < 0 ∧
    b^3 - 15 * b^2 * d + 63 * b * d^2 - 45 * d^3 > 0 ∧
    3 * 24 < 5 * 16 ∧
    5 * (4 * d) < a * 24 ∧
    b * 4 < 4 * d := by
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
