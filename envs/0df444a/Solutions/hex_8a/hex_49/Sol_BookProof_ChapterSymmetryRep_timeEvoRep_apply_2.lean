-- Prove2me | solution 2 for BookProof.ChapterSymmetryRep.timeEvoRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:38:00.714706+00:00
-- url     : https://prove2.me/submissions/b84e3b3d-a91b-4c50-b10b-2ac9422f0b7c

-- Generated from ChapterSymmetryRep.lean — theorem BookProof.ChapterSymmetryRep.timeEvoRep_apply
import Mathlib
import Definitions.hex_7e.hex_53.Def_ChapterSymmetryRep
import Definitions.hex_8e.hex_3c.Def_ChapterConservative
open BookProof.ChapterConservative
open BookProof.ChapterSymmetryRep


open scoped Matrix


open BookProof.ChapterConservative

variable {n : Type*} [Fintype n] [DecidableEq n]
theorem solution (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (timeEvoRep H hH (Multiplicative.ofAdd t) : Matrix n n ℂ) = timeEvo H t := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
