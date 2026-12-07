-- Prove2me | solution 2 for QEC.Distillation.HH18Parameterized.physicalErrorWords_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:03:38.956152+00:00
-- url     : https://prove2.me/submissions/9f523495-3af4-4fcb-bfd8-de4dda8f9fae

import Definitions.hex_9a.hex_a5.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_Preparation
import Definitions.hex_8e.hex_f8.Def_QEC_Distillation_Triorthogonal_NoisyInjection
import Definitions.hex_96.hex_a0.Def_QEC_Distillation_LowOverheadProtocol_Core_PhaseInjection
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_fe.hex_8c.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_ResourceMeasurement
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.PauliSymplectic
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
theorem solution (m w : Nat) :
    (physicalErrorWords m w).card = Fintype.card (PhysicalErrorWord m w) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
