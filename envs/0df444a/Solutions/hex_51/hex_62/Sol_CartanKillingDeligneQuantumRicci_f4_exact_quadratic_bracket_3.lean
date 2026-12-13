-- Prove2me | solution 3 for CartanKillingDeligneQuantumRicci.f4_exact_quadratic_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.338898+00:00
-- url     : https://prove2.me/submissions/d86d43bd-e80a-466a-a245-0da30bea8bbc

import Mathlib
theorem solution :
    let P (p q : Int) := 5355 * p * p - 50022 * p * q + 51692 * q * q
    25011 * 25011 - 5355 * 51692 = 348739461 ∧
    P 11832 10000 > 0 ∧
    P 11833 10000 < 0 ∧
    11833 * 5355 < 25011 * 10000 ∧
    19 * 10000 < 11832 * 24 := by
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
