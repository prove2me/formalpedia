-- Prove2me | solution 3 for BookProof.ChapterFreeFieldBornSurj.bornSection_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:24.854427+00:00
-- url     : https://prove2.me/submissions/949e66cf-b17e-49ea-b29f-5c29cae895ad

-- Generated from ChapterFreeFieldBornSurj.lean — theorem BookProof.ChapterFreeFieldBornSurj.bornSection_apply
import Definitions.hex_01.hex_12.Def_ChapterFreeFieldGaussian
import Definitions.hex_47.hex_a0.Def_ChapterFreeFieldSphere
import Definitions.hex_b4.hex_4e.Def_ChapterFreeFieldSphereSupport
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Mathlib
import Definitions.hex_0f.hex_4e.Def_ChapterFreeFieldBornSurj
open BookProof.ChapterFreeFieldBornSurj

variable {n : ℕ}


open MeasureTheory
open BookProof.ChapterFreeFieldGaussian BookProof.ChapterFreeFieldSphere
open BookProof.ChapterFreeFieldSphereSupport BookProof.ChapterFreeFieldBorn
theorem solution (p : Fin n → ℝ) (k : Fin n) :
    bornSection p k = Real.sqrt (p k) := by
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
  | (try unfold bornSection; try unfold Real.sqrt; first | rfl | simp_all | ring | omega | grind | aesop)
