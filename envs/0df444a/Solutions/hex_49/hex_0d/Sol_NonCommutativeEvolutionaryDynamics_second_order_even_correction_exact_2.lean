-- Prove2me | solution 2 for NonCommutativeEvolutionaryDynamics.second_order_even_correction_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:51.365669+00:00
-- url     : https://prove2.me/submissions/e02cadd0-577d-4e29-9233-ff72838bdf65

import Mathlib
import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics
theorem solution :
    binom 2 1 = 2 ∧
    binom 4 2 = 6 ∧
    (4 * binom 4 1 + binom 4 0) * (3 * 3) = 153 ∧
    64 * 4 * 32 = 8192 ∧
    binom 6 3 = 20 ∧
    36 * binom 6 2 + 9 * binom 6 1 + 4 * binom 6 0 = 598 ∧
    25 * 299 = 7475 ∧
    256 * 18 * 128 = 589824 := by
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
