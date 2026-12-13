-- Prove2me | solution 3 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm62_s1_uc1_be2_bijection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:04.177871+00:00
-- url     : https://prove2.me/submissions/8124a931-2998-41fb-b0c5-4cd36b177d81

import Mathlib
import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q
theorem solution (uc uc1 q_c1b uc2 be2 : Int)
    (hcons : uc = uc1 + q_c1b + uc2) (hu2 : 0 ≤ uc2) (hbij : be2 ≤ q_c1b) :
    uc1 + be2 ≤ uc := by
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
