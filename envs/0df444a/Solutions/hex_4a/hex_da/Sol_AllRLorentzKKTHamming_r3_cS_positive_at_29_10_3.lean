-- Prove2me | solution 3 for AllRLorentzKKTHamming.r3_cS_positive_at_29_10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:44.95599+00:00
-- url     : https://prove2.me/submissions/589f2199-26b0-4921-9fce-f3c8b67415c3

import Mathlib
import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    let s0n : Int := 29; let s0d : Int := 10
    let p2n : Int := 52448; let p2d : Int := 100000
    (s0n + 2 * s0d) ^ 2 * p2n < 2 * s0n ^ 2 * p2d := by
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
