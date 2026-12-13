-- Prove2me | solution 2 for JohnsonHalvedCubeSNFCore.t08_j6_3_j7_3_j8_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:38:45.687967+00:00
-- url     : https://prove2.me/submissions/e51e8c88-e76b-4cee-9a1a-20fbe8b2278d

import Mathlib
import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore
theorem solution : 4 + 2 + 14 = 20 ∧ 6 + 1 + 28 = 35 ∧ 7 + 1 + 48 = 56 := by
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
