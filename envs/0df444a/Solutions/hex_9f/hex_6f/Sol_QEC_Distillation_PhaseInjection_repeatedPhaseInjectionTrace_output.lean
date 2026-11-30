-- Prove2me | solution 1 for QEC.Distillation.PhaseInjection.repeatedPhaseInjectionTrace_output
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T14:37:15.017783+00:00
-- url     : https://prove2.me/submissions/6dccc0aa-9c7a-4069-9027-2be58ab7ae6d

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
namespace QEC.Distillation.PhaseInjection
theorem _root_.solution (theta : Real) (coins : List Bool)
    (psi : QubitSpace) (hpsi : ‖psi‖ = 1) :
    (repeatedPhaseInjectionTrace theta coins psi hpsi).1 =
      repeatedPhaseInjection theta coins psi hpsi := by
  induction coins generalizing psi with
  | nil => rfl
  | cons coin coins ih =>
      rw [repeatedPhaseInjectionTrace, repeatedPhaseInjection]
      exact ih (oneShotAttempt psi theta hpsi coin)
        (oneShotAttempt_norm psi theta hpsi coin)
end QEC.Distillation.PhaseInjection
