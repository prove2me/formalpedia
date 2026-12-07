-- Prove2me | solution 2 for QEC.Distillation.HH18NoisyInput.tInvResourceErrorDensity_zero_eq_phaseStateDensity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:02:19.843042+00:00
-- url     : https://prove2.me/submissions/1ae71616-417c-4252-87f8-453521062f22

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
