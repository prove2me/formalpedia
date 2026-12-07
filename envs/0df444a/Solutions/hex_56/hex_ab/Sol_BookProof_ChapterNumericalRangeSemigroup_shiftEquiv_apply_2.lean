-- Prove2me | solution 2 for BookProof.ChapterNumericalRangeSemigroup.shiftEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:38:08.758481+00:00
-- url     : https://prove2.me/submissions/7b533271-3c1c-4766-b6c6-0be3e95306d6

-- Generated from ChapterNumericalRangeSemigroup.lean — theorem BookProof.ChapterNumericalRangeSemigroup.shiftEquiv_apply
import Mathlib
import Definitions.hex_36.hex_e8.Def_ChapterNumericalRangeSemigroup
import Definitions.hex_81.hex_5d.Def_ChapterContinuityUnitaryInfinite
open BookProof.ChapterContinuityUnitaryInfinite
open BookProof.ChapterNumericalRangeSemigroup


open scoped InnerProductSpace


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem solution {A : E →L[ℂ] E} {ω : ℝ} (h : NumReLE A ω) {z : ℂ} (hz : ω < z.re)
    (x : E) : shiftEquiv h hz x = (z • (1 : E →L[ℂ] E) - A) x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
