-- Prove2me | solution 3 for QEC.Distillation.PhaseInjection.repeatedPhaseInjectionTrace_ledger
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:02:49.334852+00:00
-- url     : https://prove2.me/submissions/974125ed-77fd-401f-a4d0-61910d7839c5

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
  | (try unfold repeatedPhaseInjectionTrace; try unfold theta; try unfold coins; first | rfl | ring | abel | norm_num | simp_all | grind)
