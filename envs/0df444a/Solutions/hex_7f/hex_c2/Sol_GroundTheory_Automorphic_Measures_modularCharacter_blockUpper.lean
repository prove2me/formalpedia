-- Prove2me | solution 1 for GroundTheory.Automorphic.Measures.modularCharacter_blockUpper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:59:26.284742+00:00
-- url     : https://prove2.me/submissions/80824700-04a3-46bc-b205-93e58b271b61

import Mathlib
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Theorems.hex_ba.hex_37.Thm_GroundTheory_Automorphic_Measures_parabolicChart_leftModulus
import Theorems.hex_c6.hex_92.Thm_GroundTheory_Automorphic_Measures_parabolicChart_rightModulus
import Theorems.hex_4c.hex_1c.Thm_GroundTheory_Automorphic_Measures_mulRightLie_inv
import Theorems.hex_48.hex_51.Thm_GroundTheory_Automorphic_Measures_LinearChart_modularCharacter_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Measure Topology Filter Set ValuativeRel Iwasawa
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Measures
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ) {α : Type*} [LinearOrder α] (β : Fin n → α)
variable {F n β}
namespace GroundTheory.Automorphic.Measures
theorem _root_.solution (p : blockUpper F n β) :
    modularCharacter p = distribHaarChar F (LinearEquiv.det (adLie F n β p)) := by
  borelize F ↥(blockUpper F n β)
  rw [(parabolicChart F n β).modularCharacter_eq p, parabolicChart_leftModulus,
    parabolicChart_rightModulus]
  have : adLie F n β p = mulRightLie F n β p⁻¹ * mulLeftLie F n β p := rfl
  rw [this, mulRightLie_inv, map_mul, map_inv, map_mul, map_inv, div_eq_mul_inv, mul_comm]
end GroundTheory.Automorphic.Measures
