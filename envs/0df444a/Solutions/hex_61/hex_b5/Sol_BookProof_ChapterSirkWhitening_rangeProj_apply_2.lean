-- Prove2me | solution 2 for BookProof.ChapterSirkWhitening.rangeProj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:39.30249+00:00
-- url     : https://prove2.me/submissions/0c1b64a0-330d-44c6-86e2-2df8fe26a43f

-- Generated from ChapterSirkWhitening.lean — theorem BookProof.ChapterSirkWhitening.rangeProj_apply
import Mathlib
import Definitions.hex_e8.hex_2b.Def_ChapterSirkWhitening
open BookProof.ChapterSirkWhitening







noncomputable section


open BookProof.ChapterH4

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
theorem solution (V : F →L[ℂ] E) (u : E) :
    rangeProj V u = V (V.adjoint u) := by 
  rfl
