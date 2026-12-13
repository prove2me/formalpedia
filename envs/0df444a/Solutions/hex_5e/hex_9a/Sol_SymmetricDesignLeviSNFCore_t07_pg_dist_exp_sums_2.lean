-- Prove2me | solution 2 for SymmetricDesignLeviSNFCore.t07_pg_dist_exp_sums
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:42.25669+00:00
-- url     : https://prove2.me/submissions/6d9352b5-33fa-4e7f-ae4d-82bc59a3bc87

import Mathlib
import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore
theorem solution :
    2 + 10 + 1 + 1 = 14 ∧
    2 + 12 + 11 + 1 = 26 ∧
    2 + 19 + 20 + 1 = 42 ∧
    2 + 30 + 28 + 1 + 1 = 62 := by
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
