-- Prove2me | solution 2 for NonTracialAsymmetricBsm.thm08_heatbath_pc_brackets
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:20.568489+00:00
-- url     : https://prove2.me/submissions/da3a90c0-f831-4643-a127-6ad47069a6c5

import Mathlib
import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2
theorem solution :
    0 < heatBathPoly 3 868 1000 ∧ heatBathPoly 3 8681 10000 < 0 ∧
    0 < heatBathPoly 4 6725 10000 ∧ heatBathPoly 4 6726 10000 < 0 ∧
    0 < heatBathPoly 5 6029 10000 ∧ heatBathPoly 5 603 1000 < 0 := by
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
