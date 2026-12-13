-- Prove2me | solution 2 for DephasingAugmentedBsm.thm26_wf4_classical_qtriv_11_mat2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:38.232926+00:00
-- url     : https://prove2.me/submissions/d03966ce-3de4-4b6a-ab6b-fc5a210c4bfb

import Mathlib
import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2
theorem solution :
    let Mcl11 : Mat2 := { a11 := 74, a12sq := 6 * 20 * 20, a22 := 88 }
    0 < Mcl11.tr ∧ Mcl11.det = 8 * wf4TrivClDetNum 1 1 ∧ 0 < Mcl11.det := by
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
