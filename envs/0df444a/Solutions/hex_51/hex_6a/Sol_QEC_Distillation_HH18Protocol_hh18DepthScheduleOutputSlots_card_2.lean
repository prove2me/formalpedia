-- Prove2me | solution 2 for QEC.Distillation.HH18Protocol.hh18DepthScheduleOutputSlots_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:02:20.324995+00:00
-- url     : https://prove2.me/submissions/11358a24-0bd9-42e9-9ddb-a237f8eb349b

import Definitions.hex_e3.hex_1c.Def_QEC_Distillation_LowOverheadProtocol_Core_OutputHandoff
import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
import Definitions.hex_49.hex_1e.Def_QEC_Distillation_LowOverheadProtocol_Core_Protocol
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Protocol
open Coding Semantics
open Coding.PauliSymplectic
open Semantics.Qubit
open scoped BigOperators
universe u
attribute [local instance 100] Fintype.ofFinite
attribute [local instance] QEC.Distillation.HH18Protocol.instProtocolClassicalDecidable
attribute [local instance] QEC.Distillation.HH18Protocol.instProtocolClassicalDecidable
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12NoisyInjection.OneQubit
open OneQubitMagic
theorem solution (depth : Nat) :
    Fintype.card (hh18DepthScheduleOutputSlots depth) = 1 ^ depth := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
