-- Prove2me | solution 2 for BookProof.ChapterSirkMultiShift.multiShiftSeq_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:16:58.231523+00:00
-- url     : https://prove2.me/submissions/d1c7a4a3-c8a6-493d-98e9-4c583a74419e

-- Generated from ChapterSirkMultiShift.lean — theorem BookProof.ChapterSirkMultiShift.multiShiftSeq_succ
import Mathlib
import Definitions.hex_b6.hex_f7.Def_ChapterSirkMultiShift
open BookProof.ChapterSirkMultiShift










noncomputable section


open BookProof.ChapterH5

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]





variable {H : E →ₗ[K] E} {v : E}
theorem solution (H : E →ₗ[K] E) (z : ℕ → K) (v : E) (k : ℕ) :
    multiShiftSeq H z v (k + 1) = H (multiShiftSeq H z v k) - z k • multiShiftSeq H z v k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
