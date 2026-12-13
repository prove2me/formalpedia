-- Prove2me | solution 2 for SymmetricDesignLeviSNFCore.t01_pg_parameters
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:00.845363+00:00
-- url     : https://prove2.me/submissions/3b120092-6b40-4e99-9382-e54f6f3a9590

import Mathlib
import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore
theorem solution :
    pgOrder 2 = 7 ∧ pgDeg 2 = 3 ∧
    pgOrder 3 = 13 ∧ pgDeg 3 = 4 ∧
    pgOrder 4 = 21 ∧ pgDeg 4 = 5 ∧
    pgOrder 5 = 31 ∧ pgDeg 5 = 6 ∧
    pgOrder 7 = 57 ∧ pgDeg 7 = 8 := by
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
