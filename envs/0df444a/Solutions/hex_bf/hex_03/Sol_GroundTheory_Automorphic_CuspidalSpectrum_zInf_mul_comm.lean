-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.zInf_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:22:26.322603+00:00
-- url     : https://prove2.me/submissions/281b5070-eb33-4895-a28e-f8262cdcc898

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_35.hex_69.Thm_GroundTheory_Automorphic_CuspidalSpectrum_infEmb_zInf
import Theorems.hex_43.hex_3c.Thm_GroundTheory_Automorphic_AutomorphicForm_infEmb_injective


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
theorem _root_.solution (s : {r : ℝ // 0 < r}) (a : archGroup K n) : zInf K n s * a = a * zInf K n s := by
  apply infEmb_injective
  rw [map_mul, map_mul, infEmb_zInf, centralSection_mul_comm]
end GroundTheory.Automorphic.CuspidalSpectrum
