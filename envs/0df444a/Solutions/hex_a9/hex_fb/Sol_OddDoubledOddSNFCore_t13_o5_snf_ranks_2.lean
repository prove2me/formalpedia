-- Prove2me | solution 2 for OddDoubledOddSNFCore.t13_o5_snf_ranks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:04.832057+00:00
-- url     : https://prove2.me/submissions/2b56988e-5d79-452a-9730-189f80125695

import Mathlib
import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore
theorem solution :
    70 + 29 + 19 + 7 + 1 = binom 9 4 ∧
    78 + 5 + 16 + 19 + 7 + 1 = binom 9 4 ∧
    83 + 7 + 9 + 18 + 1 + 8 = binom 9 4 := by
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
