-- Prove2me | solution 3 for QuditBH.rot50_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:28.269566+00:00
-- url     : https://prove2.me/submissions/91461305-c114-4340-b84f-b809b523a587

import Mathlib
import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution :
    rot50 0 0 * (rot50 1 1 * rot50 2 2 - rot50 1 2 * rot50 2 1) -
    rot50 0 1 * (rot50 1 0 * rot50 2 2 - rot50 1 2 * rot50 2 0) +
    rot50 0 2 * (rot50 1 0 * rot50 2 1 - rot50 1 1 * rot50 2 0) = 125000 := by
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
