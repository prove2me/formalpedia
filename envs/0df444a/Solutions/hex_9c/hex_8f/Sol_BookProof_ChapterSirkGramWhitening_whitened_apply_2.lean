-- Prove2me | solution 2 for BookProof.ChapterSirkGramWhitening.whitened_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:42:08.035827+00:00
-- url     : https://prove2.me/submissions/9f17e6ad-dc86-4a0c-9611-e16416b2d86a

-- Generated from ChapterSirkGramWhitening.lean — theorem BookProof.ChapterSirkGramWhitening.whitened_apply
import Mathlib
import Definitions.hex_ab.hex_77.Def_ChapterSirkGramWhitening
open BookProof.ChapterSirkGramWhitening








noncomputable section


open scoped InnerProductSpace
open Matrix
open BookProof.ChapterH4 BookProof.ChapterSirkWhitening

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem solution {m : ℕ} (w : Fin m → E)
    (T : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (c : EuclideanSpace ℂ (Fin m)) : whitened w T c = synthesis w (T c) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
