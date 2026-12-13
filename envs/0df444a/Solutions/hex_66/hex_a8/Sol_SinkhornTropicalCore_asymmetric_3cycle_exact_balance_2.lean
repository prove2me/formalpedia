-- Prove2me | solution 2 for SinkhornTropicalCore.asymmetric_3cycle_exact_balance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:30.788383+00:00
-- url     : https://prove2.me/submissions/66fcf7c6-391c-4062-b963-f6b6d0bda585

import Mathlib
import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore
theorem solution (w1 w2 w3 : Int) :
    let W := w1 + w2 + w3
    let f1 : Int := 0
    let f2 : Int := W - 3 * w1
    let f3 : Int := 2 * W - 3 * w1 - 3 * w2
    3 * w1 - f1 + f2 = W ∧ 3 * w2 - f2 + f3 = W ∧ 3 * w3 - f3 + f1 = W := by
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
