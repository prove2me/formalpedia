-- Prove2me | solution 2 for SymmetricDesignLeviSNFCore.t02_hamada_prank_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:13.829482+00:00
-- url     : https://prove2.me/submissions/a7575724-1f1b-423d-907f-3493e088b8d9

import Mathlib
import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore
theorem solution :
    pgHamadaPrime 2 = 4 ∧
    pgHamadaPrime 3 = 7 ∧
    3 * 3 + 1 = 10 ∧
    pgHamadaPrime 5 = 16 ∧
    pgHamadaPrime 7 = 29 := by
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
