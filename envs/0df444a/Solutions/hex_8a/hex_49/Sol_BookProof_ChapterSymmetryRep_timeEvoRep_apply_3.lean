-- Prove2me | solution 3 for BookProof.ChapterSymmetryRep.timeEvoRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:12:36.451504+00:00
-- url     : https://prove2.me/submissions/fa4957de-101d-40fa-9c33-7a16cdadf294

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold timeEvo; first | rfl | simp_all | ring | omega | grind | aesop)
