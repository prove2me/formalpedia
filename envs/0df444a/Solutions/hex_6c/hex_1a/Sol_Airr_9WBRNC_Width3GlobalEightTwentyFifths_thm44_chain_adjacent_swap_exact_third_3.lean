-- Prove2me | solution 3 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm44_chain_adjacent_swap_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:47.084115+00:00
-- url     : https://prove2.me/submissions/c137d8f3-c725-45b9-a041-c9e9c22906ce

import Mathlib
import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q
theorem solution (S p_pre p_mid p_post d : Int)
    (hsum : p_pre + p_mid + p_post = S)
    (hpre : p_pre ≤ d) (hpost : p_post ≤ d) (hswap : p_mid ≤ p_pre) :
    S ≤ 3 * d := by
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
