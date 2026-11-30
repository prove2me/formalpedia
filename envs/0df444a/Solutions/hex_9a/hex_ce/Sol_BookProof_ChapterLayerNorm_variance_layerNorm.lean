-- Prove2me | solution 1 for BookProof.ChapterLayerNorm.variance_layerNorm
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T15:27:02.659135+00:00
-- url     : https://prove2.me/submissions/29691403-f35d-425e-8675-98b9a158d8fa

-- Generated from ChapterLayerNorm.lean — solution of BookProof.ChapterLayerNorm.variance_layerNorm
import Mathlib
import Definitions.hex_b2.hex_4b.Def_ChapterLayerNorm
import Theorems.hex_8d.hex_f4.Thm_BookProof_ChapterLayerNorm_sum_sq_layerNorm
import Theorems.hex_e7.hex_d4.Thm_BookProof_ChapterLayerNorm_mean_layerNorm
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
    variance (layerNorm x) = 1 := by

  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [variance, mean_layerNorm hd x]
  simp only [sub_zero]
  rw [sum_sq_layerNorm hd hx, div_self hd']
