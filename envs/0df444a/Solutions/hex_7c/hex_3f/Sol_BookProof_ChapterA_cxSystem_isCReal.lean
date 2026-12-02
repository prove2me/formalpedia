-- Prove2me | solution 1 for BookProof.ChapterA.cxSystem_isCReal
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:12:11.634585+00:00
-- url     : https://prove2.me/submissions/2e40d47c-eea0-494f-a2b1-b08afa645f30

-- Generated from ChapterA1c.lean — theorem BookProof.ChapterA.cxSystem_isCReal
import Mathlib
import Definitions.hex_82.hex_d7.Def_ChapterA1c
import Definitions.hex_79.hex_42.Def_ChapterA
import Definitions.hex_3e.hex_64.Def_ChapterA1
import Definitions.hex_99.hex_bf.Def_Complexification
import Theorems.hex_d9.hex_ed.Thm_BookProof_Complexification_cxConj_isConjugation
open BookProof.ChapterA
open BookProof.ChapterA
open BookProof.ChapterA.AntiUnitary


open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace
open BookProof.Complexification

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
theorem solution (M : System ℝ W) : IsCReal (cxSystem M) := by
  exact ⟨BookProof.Complexification.Cx.cxConj, BookProof.Complexification.cxConj_isConjugation M⟩
