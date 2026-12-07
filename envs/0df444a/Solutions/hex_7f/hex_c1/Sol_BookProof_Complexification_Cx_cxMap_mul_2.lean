-- Prove2me | solution 2 for BookProof.Complexification.Cx.cxMap_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:24:49.748538+00:00
-- url     : https://prove2.me/submissions/3d4e29e0-a9d5-4a60-a7fa-236946ae5748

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
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
