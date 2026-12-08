-- Prove2me | solution 2 for QEC.Distillation.PhaseInjection.repeatedPhaseInjectionTrace_ledger
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:07:34.394501+00:00
-- url     : https://prove2.me/submissions/eda6f72e-68a4-4761-982d-1f535d71f44e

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
theorem solution (theta : Real) (coins : List Bool)
    (psi : QubitSpace) (hpsi : ‖psi‖ = 1) :
    (repeatedPhaseInjectionTrace theta coins psi hpsi).2 =
      repeatedPhaseInjectionLedger theta coins psi hpsi := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
