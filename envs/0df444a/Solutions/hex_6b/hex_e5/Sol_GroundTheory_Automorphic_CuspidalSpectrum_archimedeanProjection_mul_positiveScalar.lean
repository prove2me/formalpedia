-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.archimedeanProjection_mul_positiveScalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:21:45.394224+00:00
-- url     : https://prove2.me/submissions/685a9ef5-ca4f-4f26-9158-e0411aa6398a

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_35.hex_69.Thm_GroundTheory_Automorphic_CuspidalSpectrum_infEmb_zInf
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
theorem _root_.solution (hn : 0 < n) (a : archGroup K n) (s : {r : ℝ // 0 < r}) :
    archP K n (a * zInf K n s) = archP K n a := by
  have h1 : archP K n (zInf K n s) = 1 := by
    rw [← retract_infEmb, infEmb_zInf]
    ext1
    rw [coe_retractOne, detModule_centralSection hn, mul_inv_cancel]
    rfl
  rw [map_mul, h1, mul_one]
end GroundTheory.Automorphic.CuspidalSpectrum
