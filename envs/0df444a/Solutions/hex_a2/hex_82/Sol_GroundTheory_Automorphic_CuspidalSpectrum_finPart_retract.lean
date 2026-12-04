-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.finPart_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:16:36.665481+00:00
-- url     : https://prove2.me/submissions/263e82f4-9c28-44b4-82d7-779a4fd898e7

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_08.hex_ce.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_retractOne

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
theorem _root_.solution (g : AdelicGLn.AdelicGL K n) : finPart K n (retractOne g : AdelicGLn.AdelicGL K n) =
    finPart K n g := by
  rw [coe_retractOne, map_mul, map_inv, finPart_centralSection, inv_one, mul_one]
end GroundTheory.Automorphic.CuspidalSpectrum
