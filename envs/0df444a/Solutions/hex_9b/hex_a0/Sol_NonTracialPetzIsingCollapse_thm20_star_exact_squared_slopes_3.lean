-- Prove2me | solution 3 for NonTracialPetzIsingCollapse.thm20_star_exact_squared_slopes
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:46.515331+00:00
-- url     : https://prove2.me/submissions/e1a563f5-0897-4091-9b77-1234db4ea96d

import Mathlib
import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse
theorem solution :
    (1 * 1 : Int) * 2 = 1 * (1 + 1) ∧
    (2 * 2 : Int) * 3 = 4 * (2 + 1) ∧
    (3 * 3 : Int) * 4 = 9 * (3 + 1) ∧
    (8 * 8 : Int) * 9 = 64 * (8 + 1) := by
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
