-- Prove2me | solution 2 for QEC.Distillation.PhaseInjection.jointProjector_eq_oneShotProjector
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:40:47.436865+00:00
-- url     : https://prove2.me/submissions/b108a588-9a06-4963-9c30-2357bb65fe81

import Definitions.hex_1e.hex_af.Def_QEC_Distillation_Universality_AdaptiveIdealClifford
import Definitions.hex_1d.hex_ba.Def_QEC_Distillation_Universality_OneQubitPhase
import Definitions.hex_4b.hex_65.Def_QEC_Distillation_Injection_PhaseRetry
import Definitions.hex_c2.hex_c2.Def_QEC_Distillation_Injection_PhaseInjection
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.PhaseInjection
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open scoped TensorProduct
theorem solution (outcome : StabilizerOutcome) :
    jointStabilizerProjector zzMeasurement.checks zzMeasurement.commute
        (fun _ => outcome) = oneShotProjector outcome := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
