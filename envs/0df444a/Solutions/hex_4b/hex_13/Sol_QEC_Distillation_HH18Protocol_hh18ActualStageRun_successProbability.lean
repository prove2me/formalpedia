-- Prove2me | solution 1 for QEC.Distillation.HH18Protocol.hh18ActualStageRun_successProbability
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T19:26:38.192607+00:00
-- url     : https://prove2.me/submissions/82ead9ac-da93-497c-9b7b-8bce9bebdff8

import Definitions.hex_e3.hex_1c.Def_QEC_Distillation_LowOverheadProtocol_Core_OutputHandoff
import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
import Definitions.hex_49.hex_1e.Def_QEC_Distillation_LowOverheadProtocol_Core_Protocol
import Theorems.hex_74.hex_88.Thm_QEC_Distillation_HH18Protocol_endpointWeight_accepted_eq_rawSuccessMass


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
    (hh18ActualStageRun epsilon hsmall depth).successProbability =
      rawSuccessMass (hh18ErrorIteration epsilon hsmall depth) := by
  change endpointWeight
      (noisyResources (hh18ErrorIteration epsilon hsmall depth)) .accepted = _
  exact endpointWeight_accepted_eq_rawSuccessMass _
end QEC.Distillation.HH18Protocol
