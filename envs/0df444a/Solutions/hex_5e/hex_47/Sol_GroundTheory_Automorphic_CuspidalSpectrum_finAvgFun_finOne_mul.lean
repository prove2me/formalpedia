-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.finAvgFun_finOne_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:31:22.693153+00:00
-- url     : https://prove2.me/submissions/74ade35a-0e8e-49f8-9ee0-754953b6af7d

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
theorem _root_.solution (g : normOneGL K n → ℂ) (v : U) (x : normOneGL K n) :
    finAvgFun U hU g (finOne K n v * x) = finAvgFun U hU g x := by
  have := compactSpace_of_isOpen U hU
  unfold finAvgFun
  rw [← integral_mul_left_eq_self (fun u : U => g ((finOne K n u)⁻¹ * (finOne K n v * x))) v]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change g ((finOne K n ((v * u : U) : AdelicGLn.integralFiniteGL K n))⁻¹ * (finOne K n v * x)) = _
  rw [Subgroup.coe_mul, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
end GroundTheory.Automorphic.CuspidalSpectrum
