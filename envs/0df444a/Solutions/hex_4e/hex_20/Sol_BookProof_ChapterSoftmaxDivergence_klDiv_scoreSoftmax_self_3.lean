-- Prove2me | solution 3 for BookProof.ChapterSoftmaxDivergence.klDiv_scoreSoftmax_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:00:37.620055+00:00
-- url     : https://prove2.me/submissions/35ed3dcc-e4f0-4319-948d-4348e34c48fd

-- Generated from ChapterSoftmaxDivergence.lean — theorem BookProof.ChapterSoftmaxDivergence.klDiv_scoreSoftmax_self
import Definitions.hex_be.hex_ce.Def_ChapterAttentionEntropy
import Mathlib
import Definitions.hex_46.hex_9b.Def_ChapterSoftmaxDivergence
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxDivergence


open scoped BigOperators

noncomputable section


open BookProof.ChapterAttentionEntropy BookProof.ChapterSoftmaxSharpness

variable {m : ℕ}
theorem solution (beta : ℝ) (s : Fin m → ℝ) (i : Fin m) :
    klDiv (scoreSoftmax beta s) (scoreSoftmax beta s) = 0 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
