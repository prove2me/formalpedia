-- Prove2me | solution 3 for QEC.Distillation.PhaseInjection.jointProjector_eq_oneShotProjector
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:40:52.786047+00:00
-- url     : https://prove2.me/submissions/8ce774f9-30bf-493b-ac2a-ddfa393c0e9a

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold jointStabilizerProjector; try unfold zzMeasurement.checks; try unfold zzMeasurement.commute; first | rfl | ring | abel | norm_num | simp_all | grind)
