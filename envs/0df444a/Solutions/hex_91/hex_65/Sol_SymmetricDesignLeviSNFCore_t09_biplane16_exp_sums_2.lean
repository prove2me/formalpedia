-- Prove2me | solution 2 for SymmetricDesignLeviSNFCore.t09_biplane16_exp_sums
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:45.468068+00:00
-- url     : https://prove2.me/submissions/4188df1e-1a4c-4e96-a5cd-d8d504329d68

import Mathlib
import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore
theorem solution :
    12 + 8 + 10 + 2 = 32 ∧
    16 + 14 + 2 = 32 ∧
    12 + 4 + 1 + 4 + 9 + 1 + 1 = 32 ∧
    16 + 1 + 13 + 1 + 1 = 32 ∧
    2 + 13 + 15 + 1 + 1 = 32 := by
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
