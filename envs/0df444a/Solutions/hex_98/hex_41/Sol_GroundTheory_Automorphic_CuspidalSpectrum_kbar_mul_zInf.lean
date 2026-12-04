-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.kbar_mul_zInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:51:46.605748+00:00
-- url     : https://prove2.me/submissions/1cdc5d08-5b5e-4afb-b877-e00c31de7079

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure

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
theorem _root_.solution (κ : archGroup K n → ℂ) (a : archGroup K n) (t : {r : ℝ // 0 < r}) :
    kbar κ (a * zInf K n t) = kbar κ a := by
  unfold kbar
  simp_rw [mul_assoc, ← map_mul]
  exact integral_mul_left_eq_self (fun s => κ (a * zInf K n s)) t
end GroundTheory.Automorphic.CuspidalSpectrum
