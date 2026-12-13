-- Prove2me | solution 2 for WeightedUnionClosed.witness_n190_L2_beats_boppana
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:24.916483+00:00
-- url     : https://prove2.me/submissions/df83ae48-967f-42d3-87ad-44121278e0f6

import Mathlib
import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed
theorem solution :
    let base := 2 ^ 4 + 1
    let sizeF1 := base ^ 38 - 1 + 2 ^ (38 * 4) - 1
    let cntX := base ^ 37 + 2 ^ (38 * 4) - 1
    let cntY := (2 ^ 3 + 1) * base ^ 37 + 2 ^ (38 * 4 - 1) - 1
    let c2 := cntY - cntX
    let W := sizeF1 + c2
    cntX + c2 = cntY ∧ 2 * cntY < 3 * W ∧
    5 * (W * W) < (3 * W - 2 * cntY) * (3 * W - 2 * cntY) := by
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
