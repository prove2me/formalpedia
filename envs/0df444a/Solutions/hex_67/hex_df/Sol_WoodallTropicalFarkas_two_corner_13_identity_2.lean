-- Prove2me | solution 2 for WoodallTropicalFarkas.two_corner_13_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:23.710508+00:00
-- url     : https://prove2.me/submissions/43a057fb-56e4-4003-9a7c-6e28573d33dd

import Mathlib
import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas
theorem solution
    (m10 m12 m30 m31 m32 f0_1 f0_3 f1_1 f1_3 b0 b1 b2 b3 : Int)
    (hf0 : f0_1 + f0_3 = b0 + b1 + b2 + b3)
    (hf1 : f1_1 + f1_3 = b0 + b1 + b2 + b3)
    (ht0 : m10 + m30 = 3 * b0)
    (ht2 : m12 + m32 = 3 * b2) :
    (m10 + m12 + m30 + m31 + m32) + b1 + b2 + 2 * b3 - (f0_1 + f0_3 + f1_3) =
    (f1_1 - b1 + m31) + b0 + 2 * b2 := by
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
