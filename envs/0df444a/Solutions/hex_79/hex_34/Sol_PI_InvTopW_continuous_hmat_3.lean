-- Prove2me | solution 3 for PI.InvTopW.continuous_hmat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:16:31.029406+00:00
-- url     : https://prove2.me/submissions/455939e6-d619-4704-8fd8-9dd82a47d712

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold HAd; first | fun_prop | continuity | measurability | simp_all | aesop)
