-- Prove2me | solution 3 for AllRLorentzKKTHamming.r3_cM_positive_at_29_10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:57.101209+00:00
-- url     : https://prove2.me/submissions/754cb45e-0b12-4a9e-a9da-7735dfdda8e0

import Mathlib
import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    let s0n : Int := 29; let s0d : Int := 10
    let p2n : Int := 52448; let p2d : Int := 100000
    let Pn : Int := 7273; let Pd : Int := 10000
    -- cM = P*(2P-1)*(2*s0+1) - ((s0+2)^2/4)*p2*P^2 > 0
    -- Clear denom: 4 * s0d^2 * p2d * Pd^2
    let lhs : Int := 4 * s0d * p2d * Pn * (2 * Pn - Pd) * (2 * s0n + s0d)
    let rhs : Int := (s0n + 2 * s0d) ^ 2 * p2n * Pn ^ 2
    rhs < lhs := by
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
