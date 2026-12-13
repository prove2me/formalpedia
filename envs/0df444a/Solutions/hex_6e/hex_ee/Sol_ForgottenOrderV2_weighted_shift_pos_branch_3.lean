-- Prove2me | solution 3 for ForgottenOrderV2.weighted_shift_pos_branch
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:00.273825+00:00
-- url     : https://prove2.me/submissions/12673d05-b284-4a6a-937a-796e73c3aeae

import Mathlib
import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2
theorem solution (l1 l2 l3 a2 b2 : Int)
    (htr : l1 + l2 + l3 = 0) (ha : a2 = 2 * l2) (hb : b2 = -2 * l3) :
    (b2 - a2) = 2 * l1 ∧ a2 = 2 * l2 ∧ (-b2) = 2 * l3 ∧ a2 + b2 = 2 * (l2 - l3) := by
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
