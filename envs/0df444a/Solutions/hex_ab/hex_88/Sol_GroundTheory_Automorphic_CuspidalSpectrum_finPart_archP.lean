-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.finPart_archP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:24:44.575347+00:00
-- url     : https://prove2.me/submissions/c701271c-695d-497c-8dbd-e1c6dab54297

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_71.hex_ee.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retract_infEmb
import Theorems.hex_a2.hex_82.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finPart_retract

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
theorem _root_.solution (a : archGroup K n) : finPart K n (archP K n a : AdelicGLn.AdelicGL K n) = 1 := by
  rw [← retract_infEmb, finPart_retract, finPart_infEmb]
end GroundTheory.Automorphic.CuspidalSpectrum
