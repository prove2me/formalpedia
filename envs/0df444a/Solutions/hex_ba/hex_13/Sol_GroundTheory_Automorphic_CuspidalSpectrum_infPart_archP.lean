-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.infPart_archP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:17:06.882565+00:00
-- url     : https://prove2.me/submissions/7f6b0b37-96af-4854-bad3-ebd03fa9c254

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_08.hex_ce.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_retractOne
import Theorems.hex_71.hex_ee.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retract_infEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (a : archGroup K n) :
    infPart K n (archP K n a : AdelicGLn.AdelicGL K n) = a * (zInf K n (detA K n a))⁻¹ := by
  rw [← retract_infEmb, coe_retractOne, map_mul, map_inv, infPart_infEmb]
  rfl
end GroundTheory.Automorphic.CuspidalSpectrum
