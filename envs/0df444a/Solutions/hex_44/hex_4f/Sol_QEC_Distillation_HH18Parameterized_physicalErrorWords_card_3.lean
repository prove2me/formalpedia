-- Prove2me | solution 3 for QEC.Distillation.HH18Parameterized.physicalErrorWords_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:07:40.819483+00:00
-- url     : https://prove2.me/submissions/cdad71e7-8896-433b-a3b5-17b72ce041da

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold physicalErrorWords; try unfold card; try unfold Fintype.card; first | rfl | omega | ring | norm_num | simp_all | grind)
