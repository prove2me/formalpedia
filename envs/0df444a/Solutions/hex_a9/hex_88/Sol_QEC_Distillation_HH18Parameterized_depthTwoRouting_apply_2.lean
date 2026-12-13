-- Prove2me | solution 2 for QEC.Distillation.HH18Parameterized.depthTwoRouting_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.527646+00:00
-- url     : https://prove2.me/submissions/4b6dada9-efe4-4b5e-9066-411340614baf

import Mathlib
import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
import Definitions.hex_fe.hex_8c.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_ResourceMeasurement
import Definitions.hex_7a.hex_c2.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_SelectedPort
import Definitions.hex_52.hex_2c.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_DepthTwoRouting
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
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12NoisyInjection.OneQubit
attribute [local instance 100] Fintype.ofFinite
theorem solution (m w : Nat)
    (parent : Fin (physicalInputCount m w)) (port : LogicalSite m w) :
    depthTwoRouting m w (parent, port) = (port, parent) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold depthTwoRouting; try unfold parent; try unfold port; first | rfl | simp_all | ring | omega | grind | aesop)
