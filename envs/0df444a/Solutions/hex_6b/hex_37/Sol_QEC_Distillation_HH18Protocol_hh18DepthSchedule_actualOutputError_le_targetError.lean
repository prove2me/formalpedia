-- Prove2me | solution 1 for QEC.Distillation.HH18Protocol.hh18DepthSchedule_actualOutputError_le_targetError
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T19:46:22.57849+00:00
-- url     : https://prove2.me/submissions/07fa8f38-d0dc-4831-981b-0b44ce486705

import Definitions.hex_e3.hex_1c.Def_QEC_Distillation_LowOverheadProtocol_Core_OutputHandoff
import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
import Definitions.hex_49.hex_1e.Def_QEC_Distillation_LowOverheadProtocol_Core_Protocol
import Theorems.hex_dc.hex_e3.Thm_QEC_Distillation_HH18Protocol_hh18ErrorIteration_le_cubicEnvelope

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
namespace QEC.Distillation.HH18Protocol
theorem _root_.solution
    (epsilon : HH18NoisyInput.DiagonalErrorRate)
    (hsmall : hh18InitialSmallDomain epsilon) (depth : Nat) :
    hh18DepthScheduleActualOutputError epsilon hsmall depth ≤
      hh18DepthScheduleTargetError epsilon depth :=
  hh18ErrorIteration_le_cubicEnvelope epsilon hsmall depth
end QEC.Distillation.HH18Protocol
