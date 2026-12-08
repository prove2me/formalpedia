-- Prove2me | solution 3 for QEC.Distillation.HH18NoisyInput.tInvResourceErrorDensity_zero_eq_phaseStateDensity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:10:06.54487+00:00
-- url     : https://prove2.me/submissions/b3a6af56-cae0-4602-ba9f-490085359edc

import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Definitions.hex_88.hex_cb.Def_QEC_Distillation_LowOverheadProtocol_Core_PuncturedReedMuller
import Definitions.hex_5a.hex_13.Def_QEC_Distillation_Core_MagicStateProtocol
import Definitions.hex_1d.hex_ba.Def_QEC_Distillation_Universality_OneQubitPhase
import Definitions.hex_a0.hex_af.Def_QEC_Semantics_Entropy_Convexity
import Definitions.hex_73.hex_48.Def_QEC_Distillation_LowOverheadProtocol_Core_NoisyInput
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18NoisyInput
open Coding Semantics
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open OneQubitMagic
open scoped BigOperators
universe u
theorem solution :
    tInvResourceErrorDensity 0 = OneQubitMagic.phaseStateDensity (-Real.pi / 4) := by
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
  | (try unfold tInvResourceErrorDensity; try unfold OneQubitMagic.phaseStateDensity; try unfold Real.pi; first | rfl | ring | abel | norm_num | simp_all | grind)
