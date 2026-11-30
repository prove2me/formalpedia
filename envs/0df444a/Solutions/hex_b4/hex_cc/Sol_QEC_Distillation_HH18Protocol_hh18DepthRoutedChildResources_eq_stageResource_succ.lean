-- Prove2me | solution 1 for QEC.Distillation.HH18Protocol.hh18DepthRoutedChildResources_eq_stageResource_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T20:35:20.293732+00:00
-- url     : https://prove2.me/submissions/02521a2c-1070-4de7-962f-b07835699fc2

import Definitions.hex_e3.hex_1c.Def_QEC_Distillation_LowOverheadProtocol_Core_OutputHandoff
import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
import Definitions.hex_49.hex_1e.Def_QEC_Distillation_LowOverheadProtocol_Core_Protocol
import Theorems.hex_ad.hex_fb.Thm_QEC_Distillation_HH18Protocol_hh18DepthStageResource_succ
import Theorems.hex_7d.hex_84.Thm_QEC_Distillation_HH18Protocol_hh18DepthFreshParentAcceptedNextInput_eq_handoff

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
    hh18DepthRoutedChildResources epsilon hsmall depth =
      hh18DepthStageResource epsilon hsmall (depth + 1) := by
  funext parent
  unfold hh18DepthRoutedChildResources
  rw [hh18DepthFreshParentAcceptedNextInput_eq_handoff]
  rw [hh18DepthStageResource_succ]
end QEC.Distillation.HH18Protocol
