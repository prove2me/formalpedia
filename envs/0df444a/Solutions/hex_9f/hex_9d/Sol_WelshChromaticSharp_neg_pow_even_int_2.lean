-- Prove2me | solution 2 for WelshChromaticSharp.neg_pow_even_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:38:38.192521+00:00
-- url     : https://prove2.me/submissions/82193915-cb36-4839-afa4-decf1541b0e9

import Mathlib
import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp
theorem solution (x : Int) (k : Nat) : (-x) ^ (2 * k) = x ^ (2 * k) := by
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
