-- Prove2me | solution 2 for OddDoubledOddSNFCore.t10_odd_girth_diam_small
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:54.849487+00:00
-- url     : https://prove2.me/submissions/7b3f5e02-2f59-4610-94a7-365e626165b9

import Mathlib
import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore
theorem solution :
    (oddDegree 3 = 3 ∧ 2 * 3 - 1 = 5) ∧
    (oddDegree 4 = 4 ∧ 2 * 4 - 1 = 7) ∧
    (oddDegree 5 = 5 ∧ 2 * 5 - 1 = 9) := by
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
