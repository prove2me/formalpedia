-- Prove2me | solution 1 for BookProof.ChapterLayerNorm.sum_sq_layerNorm
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T15:24:26.32816+00:00
-- url     : https://prove2.me/submissions/43dd54cf-1961-4df8-b185-459100cc977b

-- Generated from ChapterLayerNorm.lean — solution of BookProof.ChapterLayerNorm.sum_sq_layerNorm
import Mathlib
import Definitions.hex_b2.hex_4b.Def_ChapterLayerNorm
import Theorems.hex_76.hex_0f.Thm_BookProof_ChapterLayerNorm_sum_sq_sub_mean_eq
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
theorem solution (hd : 0 < d) {x : Fin d → ℝ} (hx : 0 < variance x) :
    ∑ i, (layerNorm x i) ^ 2 = (d : ℝ) := by

  have hs : (Real.sqrt (variance x)) ^ 2 = variance x := Real.sq_sqrt hx.le
  have hsne : variance x ≠ 0 := hx.ne'
  simp only [layerNorm, div_pow, hs, ← Finset.sum_div]
  rw [sum_sq_sub_mean_eq hd x, mul_div_assoc, div_self hsne, mul_one]
