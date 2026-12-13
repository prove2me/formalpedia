-- Prove2me | solution 2 for WeightedUnionClosed.witness_n15_L2_beats_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:13.604981+00:00
-- url     : https://prove2.me/submissions/e209d26b-0bc8-4458-ac33-98826895ce5c

import Mathlib
import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed
theorem solution :
    let sizeF1 := (2 ^ 2 + 1) ^ 5 - 1 + 2 ^ 10 - 1
    let cntX := (2 ^ 2 + 1) ^ 4 + 2 ^ 10 - 1
    let cntY := (2 ^ 1 + 1) * (2 ^ 2 + 1) ^ 4 + 2 ^ 9 - 1
    let c2 := cntY - cntX
    let W := sizeF1 + c2
    sizeF1 = 4147 ∧ cntX = 1648 ∧ cntY = 2386 ∧ c2 = 738 ∧ W = 4885 ∧
    cntX + c2 = cntY ∧ 2 * cntY < W := by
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
