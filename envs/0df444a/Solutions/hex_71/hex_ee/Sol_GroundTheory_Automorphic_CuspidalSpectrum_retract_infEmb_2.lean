-- Prove2me | solution 2 for GroundTheory.Automorphic.CuspidalSpectrum.retract_infEmb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:25:42.236063+00:00
-- url     : https://prove2.me/submissions/553e8015-abae-4b34-bc59-324e19a49612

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
theorem solution (a : archGroup K n) : retractOne (infEmb K n a) = archP K n a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
