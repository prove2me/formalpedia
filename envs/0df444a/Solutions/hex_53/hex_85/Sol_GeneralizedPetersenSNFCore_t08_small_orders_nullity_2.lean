-- Prove2me | solution 2 for GeneralizedPetersenSNFCore.t08_small_orders_nullity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:41.575632+00:00
-- url     : https://prove2.me/submissions/95c1d377-c4b1-404f-bbbf-ead82d64f897

import Mathlib
import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore
theorem solution :
    nullityGP2A 6 = 2 ∧ nullityGP2A 7 = 0 ∧ nullityGP2A 9 = 2 ∧
    nullityGP2A 15 = 2 ∧ nullityGP2A 20 = 4 := by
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
