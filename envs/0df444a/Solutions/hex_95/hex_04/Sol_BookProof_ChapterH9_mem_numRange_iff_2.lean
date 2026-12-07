-- Prove2me | solution 2 for BookProof.ChapterH9.mem_numRange_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:15.339327+00:00
-- url     : https://prove2.me/submissions/1ca18bc8-cb04-4b72-a740-761673dc4aaf

-- Generated from ChapterH9.lean — theorem BookProof.ChapterH9.mem_numRange_iff
import Mathlib
import Definitions.hex_2d.hex_ef.Def_ChapterH9
open BookProof.ChapterH9


noncomputable section


open BookProof.ChapterH1 BookProof.ChapterH4 BookProof.ChapterH5 BookProof.ChapterH6
open BookProof.ChapterH8
open ContinuousLinearMap


variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
theorem solution {X : E →L[ℂ] E} {c : ℂ} :
    c ∈ numRange X ↔ ∃ x : E, ‖x‖ = 1 ∧ (inner ℂ x (X x) : ℂ) = c := by 
  exact Iff.rfl
