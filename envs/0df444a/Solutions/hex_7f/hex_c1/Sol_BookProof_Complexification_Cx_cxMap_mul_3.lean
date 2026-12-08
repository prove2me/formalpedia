-- Prove2me | solution 3 for BookProof.Complexification.Cx.cxMap_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:47:19.430501+00:00
-- url     : https://prove2.me/submissions/7e94f6fe-a4a8-4320-8959-e27e844c3cb8

-- Generated from Complexification.lean — theorem BookProof.Complexification.Cx.cxMap_mul
import Mathlib
import Definitions.hex_99.hex_bf.Def_Complexification
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL.CoreData
open BookProof.Complexification
open BookProof.Complexification.Cx


open scoped RealInnerProductSpace
open RCLike


set_option linter.unusedSectionVars false

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem solution (m n : W →L[ℝ] W) : cxMap (m * n) = cxMap m * cxMap n := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold cxMap; first | rfl | ring | abel | norm_num | simp_all | grind)
