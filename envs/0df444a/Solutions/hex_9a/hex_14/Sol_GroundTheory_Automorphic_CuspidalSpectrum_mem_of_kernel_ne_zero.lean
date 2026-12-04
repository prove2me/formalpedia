-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.mem_of_kernel_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:31:03.544731+00:00
-- url     : https://prove2.me/submissions/08f28135-7686-43bc-9f93-1a8472dae34d

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_e3.hex_f5.Thm_GroundTheory_Automorphic_CuspidalSpectrum_detA_zInf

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
theorem _root_.solution (hn : 0 < n) {κ : archGroup K n → ℂ} {a : archGroup K n}
    {s : {r : ℝ // 0 < r}} (h : κ (a * zInf K n s) ≠ 0) :
    s * detA K n a ∈ detA K n '' tsupport κ :=
  ⟨a * zInf K n s, subset_tsupport _ h, by rw [map_mul, detA_zInf hn, mul_comm]⟩
end GroundTheory.Automorphic.CuspidalSpectrum
