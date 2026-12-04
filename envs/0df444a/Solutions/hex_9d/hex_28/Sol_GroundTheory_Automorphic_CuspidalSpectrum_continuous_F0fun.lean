-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.continuous_F0fun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:34.877393+00:00
-- url     : https://prove2.me/submissions/c756e299-3883-4c15-adc6-bc0133ef4cab

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_d7.hex_8f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_continuous_kbar
import Theorems.hex_03.hex_dd.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isClopen_finUSet
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp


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
variable (U : Subgroup (AdelicGLn.integralFiniteGL K n))
  (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (hn : 0 < n) {κ : archGroup K n → ℂ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) : Continuous (F0fun U hU κ) :=
  (isClopen_finUSet U hU).continuous_indicator
    ((continuous_kbar hn hκ hκc).comp (continuous_infPart.comp continuous_subtype_val))
end GroundTheory.Automorphic.CuspidalSpectrum
