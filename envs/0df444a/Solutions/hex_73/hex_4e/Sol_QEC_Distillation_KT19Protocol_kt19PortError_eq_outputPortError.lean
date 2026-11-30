-- Prove2me | solution 1 for QEC.Distillation.KT19Protocol.kt19PortError_eq_outputPortError
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-09T14:35:37.660029+00:00
-- url     : https://prove2.me/submissions/995e5499-9e51-4a1b-9404-008139638dab

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_c3.hex_aa.Def_QEC_Distillation_PrimeQuditProtocol_MagicResource
import Definitions.hex_38.hex_2c.Def_QEC_Distillation_PrimeQuditProtocol_P11CubicBridge
import Definitions.hex_5a.hex_13.Def_QEC_Distillation_Core_MagicStateProtocol
import Definitions.hex_1b.hex_7b.Def_QEC_Distillation_Core_Overhead
import Definitions.hex_3d.hex_01.Def_QEC_Distillation_Core_FiniteInstrumentBinaryRun
import Definitions.hex_e3.hex_39.Def_QEC_Distillation_Core_FiniteDecodedTrace
import Definitions.hex_1a.hex_62.Def_QEC_Semantics_Instruments_Branches_BranchOperatorLinear
import Definitions.hex_39.hex_64.Def_QEC_Semantics_Instruments_Sequential_Composition
import Definitions.hex_45.hex_fb.Def_QEC_Distillation_PrimeQuditProtocol_Protocol

set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.KT19Protocol
open Semantics
open QEC.Coding
open QEC.Coding.KT19ReedSolomon
open QEC.Distillation.KT19PrimeQuditCSS
open QEC.Distillation.KT19MagicResource.KT19PrimeQuditCSS
open QEC.Distillation.KT19P11ReedSolomonCubicBridge
attribute [local instance]
  QEC.Distillation.KT19PrimeQuditCSS.primeQuditRegisterLabelFintype
attribute [local instance] QEC.Distillation.KT19Protocol.instKT19ProtocolClassicalDecidable
attribute [local instance] QEC.Distillation.KT19Protocol.instKT19ProtocolClassicalDecidable
universe u
variable (p : Nat) [NeZero p]
variable {Site : Type u} [Fintype Site] [DecidableEq Site]
variable {q : Nat} [NeZero q] [Fact q.Prime]
variable {Logical Stabilizer : Type u} [Fintype Logical] [Fintype Stabilizer]
namespace QEC.Distillation.KT19Protocol
theorem _root_.solution
    (R : CubicRowFamily q Logical Stabilizer Site)
    (mu : ZMod q → ℝ) (hmu_nonneg : ∀ a : ZMod q, 0 ≤ mu a)
    (hmu_sum : ∑ a : ZMod q, mu a = 1)
    (hpos : 0 < kt19EndpointWeight R mu hmu_nonneg hmu_sum .accepted)
    (port : Logical) :
    kt19PortError R mu hmu_nonneg hmu_sum hpos port =
      kt19OutputPortError
        ((kt19DecoderChannel R).mapDensity
          (kt19EndpointConditional R mu hmu_nonneg hmu_sum .accepted hpos)) port :=
  rfl
end QEC.Distillation.KT19Protocol
