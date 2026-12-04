-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.retractOne_mul_finEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:16:39.75092+00:00
-- url     : https://prove2.me/submissions/e9b92681-3e30-4afc-b2e4-071ea61750d7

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
theorem _root_.solution (g : AdelicGLn.AdelicGL K n) {u : AdelicGLn.FiniteAdelicGL K n}
    (hu : u ∈ AdelicGLn.integralFiniteGL K n) :
    retractOne (g * finEmb K n u) = retractOne g * finOne K n ⟨u, hu⟩ := by
  have h1 : detModule K n (finEmb K n u) = 1 :=
    (mem_normOneGL_iff_detModule).1 (finOne K n ⟨u, hu⟩).2
  ext1
  rw [coe_retractOne, Subgroup.coe_mul, coe_retractOne, coe_finOne, map_mul, h1, mul_one, mul_assoc,
    ← centralSection_inv_mul_comm, ← mul_assoc]
end GroundTheory.Automorphic.CuspidalSpectrum
