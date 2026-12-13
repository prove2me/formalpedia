-- Prove2me | solution 2 for CliffordSchurWeyl.thm34_n2_full_separation_ladder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:29.741479+00:00
-- url     : https://prove2.me/submissions/ad17ee1b-dda0-400b-a98e-4088e5c57cd6

import Mathlib
import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl
theorem solution :
    (-1 * 36 < -11 * 3) ∧
    (-11 * 25 < -7 * 36) ∧
    (-7 * 5 < -1 * 25) ∧
    (-1 < 0) ∧
    (0 < 7) ∧
    (7 * 15 < 1 * 135) ∧
    (1 * 5 < 1 * 15) ∧
    (1 * 15 < 7 * 5) ∧
    (7 < 11) ∧
    (11 < 15) := by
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
