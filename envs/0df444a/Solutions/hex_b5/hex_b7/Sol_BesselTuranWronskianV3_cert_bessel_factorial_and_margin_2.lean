-- Prove2me | solution 2 for BesselTuranWronskianV3.cert_bessel_factorial_and_margin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:17.193054+00:00
-- url     : https://prove2.me/submissions/309e2c19-ca0e-4e4b-a4ae-af7084dd254e

import Mathlib
import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3
theorem solution :
    (4 * ((2 : Int) ^ 4 - 4 * 1 ^ 4) = 3 * 2 ^ 4) ∧
    (fact 2 * fact 3 ≤ fact 4 ∧ fact 3 * fact 4 ≤ fact 6 ∧ fact 4 * fact 4 ≤ fact 7) ∧
    (4 * fact 5 ≤ fact 6 ∧ 5 * fact 6 ≤ fact 7) := by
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
