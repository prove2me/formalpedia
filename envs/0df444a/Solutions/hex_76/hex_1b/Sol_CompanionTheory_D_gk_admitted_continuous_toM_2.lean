-- Prove2me | solution 2 for CompanionTheory.D.gk.admitted.continuous_toM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:47:40.054567+00:00
-- url     : https://prove2.me/submissions/dbfb2cb1-7452-438c-880a-4628506d2091

import Definitions.hex_92.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_MapStdPoly
import Definitions.hex_61.hex_99.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_InPCommutatorOfInK
import Definitions.hex_10.hex_82.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfFiniteRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ContDiff
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.admitted
open PI.UpqRep
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution : Continuous (toM : UJ ε → Matrix (Fin n) (Fin n) ℂ) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
