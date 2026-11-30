-- Prove2me | solution 1 for BookProof.ChapterLayerNorm.abs_inner_layerNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T15:27:26.917706+00:00
-- url     : https://prove2.me/submissions/5e65ab48-2392-42cd-b255-29f301c8f83f

-- Generated from ChapterLayerNorm.lean — solution of BookProof.ChapterLayerNorm.abs_inner_layerNorm_le
import Mathlib
import Definitions.hex_b2.hex_4b.Def_ChapterLayerNorm
import Theorems.hex_8d.hex_f4.Thm_BookProof_ChapterLayerNorm_sum_sq_layerNorm
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Definitions.hex_5e.hex_75.Def_ChapterTotalVariance
open BookProof.ChapterLayerNorm



open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (hd : 0 < d) {x y : Fin d → ℝ} (hx : 0 < variance x)
    (hy : 0 < variance y) :
    |∑ i, layerNorm x i * layerNorm y i| ≤ (d : ℝ) := by

  have hcs : (∑ i, layerNorm x i * layerNorm y i) ^ 2
      ≤ (∑ i, (layerNorm x i) ^ 2) * (∑ i, (layerNorm y i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [sum_sq_layerNorm hd hx, sum_sq_layerNorm hd hy] at hcs
  have hd' : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith [abs_nonneg (∑ i, layerNorm x i * layerNorm y i),
    sq_abs (∑ i, layerNorm x i * layerNorm y i)]
