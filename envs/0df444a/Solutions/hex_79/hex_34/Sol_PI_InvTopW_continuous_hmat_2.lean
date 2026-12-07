-- Prove2me | solution 2 for PI.InvTopW.continuous_hmat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:38:53.871578+00:00
-- url     : https://prove2.me/submissions/e6fadce5-bcc0-4098-969f-7b36e33ca250

import Mathlib
import Definitions.hex_6c.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_EntriesLat
import Definitions.hex_d8.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_ContinuousOfHAInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.InvTopW
open NumberField IsDedekindDomain Matrix Topology Filter
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism.L2.SG.AdBridge PI.AdBridgeSteps
variable (I : AutInst)
theorem solution : Continuous (fun h : HAd I => hmat I h) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
