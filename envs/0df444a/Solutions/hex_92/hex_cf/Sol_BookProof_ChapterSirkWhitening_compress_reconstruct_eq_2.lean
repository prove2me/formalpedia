-- Prove2me | solution 2 for BookProof.ChapterSirkWhitening.compress_reconstruct_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:12:20.063191+00:00
-- url     : https://prove2.me/submissions/c30bba5e-8a70-4875-b339-db957bb3ab21

-- Generated from ChapterSirkWhitening.lean — theorem BookProof.ChapterSirkWhitening.compress_reconstruct_eq
import Mathlib
import Definitions.hex_e8.hex_2b.Def_ChapterSirkWhitening
open BookProof.ChapterSirkWhitening







noncomputable section


open BookProof.ChapterH4

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
theorem solution (V : F →L[ℂ] E) (X : E →L[ℂ] E) :
    V.comp ((compress V X).comp V.adjoint) = (rangeProj V).comp (X.comp (rangeProj V)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
