-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.completedLFunction_two_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:18:42.426585+00:00
-- url     : https://prove2.me/submissions/72e746d3-1eb7-43f1-b61b-0bf7ff8f2642

import Mathlib
import Definitions.hex_13.hex_87.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremTrivial
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Theorems.hex_52.hex_79.Thm_GroundTheory_Global_HeckeCharacter_discrNormConductor_cpow_ne_zero
import Theorems.hex_16.hex_c4.Thm_GroundTheory_Global_HeckeCharacter_completedLFunction_eq
import Theorems.hex_4c.hex_0e.Thm_GroundTheory_Global_HeckeCharacter_LFunction_ne_zero
import Theorems.hex_46.hex_b8.Thm_GroundTheory_Global_HeckeCharacter_gammaFactor_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution : χ.completedLFunction 2 ≠ 0 := by
  rw [χ.completedLFunction_eq (by norm_num)]
  exact mul_ne_zero (mul_ne_zero (χ.discrNormConductor_cpow_ne_zero _)
    (χ.gammaFactor_ne_zero (by norm_num))) (χ.LFunction_ne_zero (by norm_num))
end GroundTheory.Global.HeckeCharacter
