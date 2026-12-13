-- Prove2me | solution 2 for UnconditionalPebbling.prop_4_3_split_budget_ge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:10.666481+00:00
-- url     : https://prove2.me/submissions/3c12d1d3-0fd0-4187-8182-1a5e849fc1d8

import Mathlib
import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling
theorem solution (a b c_h c_h' tot s_K s_I : Nat)
    (ha : 1 ≤ a) (htot : a + b + 1 ≤ tot) (hsK : s_K ≤ a - 1) (hsI : s_I ≤ b)
    (hch1 : 1 ≤ c_h) (hacc : 2 * c_h' = tot + c_h - s_K - s_I) :
    2 ≤ c_h' := by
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
