-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:03:33.549164+00:00
-- url     : https://prove2.me/submissions/baf04194-27fb-4f45-aeaa-14b4d9c8f74d

import Mathlib
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (U : Subgroup (AdelicGLn.integralFiniteGL K n)) (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ)
    (x : normOneGL K n) : finAvg U hU g x = finAvgFun U hU g x := rfl
end GroundTheory.Automorphic.CuspidalSpectrum
