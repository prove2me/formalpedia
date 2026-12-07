-- Prove2me | solution 2 for BookProof.ChapterSoftmaxDivergence.fisherInformation_eq_varScore
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:00:57.35879+00:00
-- url     : https://prove2.me/submissions/65ef1eb6-63bf-4de0-aa01-f816c0f80467

-- Generated from ChapterSoftmaxDivergence.lean — theorem BookProof.ChapterSoftmaxDivergence.fisherInformation_eq_varScore
import Definitions.hex_be.hex_ce.Def_ChapterAttentionEntropy
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Mathlib
import Definitions.hex_46.hex_9b.Def_ChapterSoftmaxDivergence
import Definitions.hex_ff.hex_7c.Def_ChapterSoftmaxFluctuation
open BookProof.ChapterSoftmaxDivergence


open scoped BigOperators

noncomputable section


open BookProof.ChapterAttentionEntropy BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxFluctuation

variable {m : ℕ}
theorem solution (beta : ℝ) (s : Fin m → ℝ) :
    fisherInformation beta s = varScore beta s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
