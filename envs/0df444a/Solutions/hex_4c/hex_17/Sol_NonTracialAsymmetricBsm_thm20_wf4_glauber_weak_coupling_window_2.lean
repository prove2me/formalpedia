-- Prove2me | solution 2 for NonTracialAsymmetricBsm.thm20_wf4_glauber_weak_coupling_window
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:08.081664+00:00
-- url     : https://prove2.me/submissions/a55398cf-09da-46b0-a7d2-0b59cd1cbbca

import Mathlib
import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2
theorem solution :
    let P_gl (gN gD : Int) := -192 * gN * gN + 54 * gN * gD + 35 * gD * gD
    0 < P_gl 1 2 ∧
    0 < P_gl 59 100 ∧
    P_gl 591 1000 < 0 ∧
    (86 * 86 < 7449 ∧ 7449 < 87 * 87) := by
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
