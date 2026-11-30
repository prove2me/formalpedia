-- Prove2me | solution 1 for QEC.Distillation.HH18Protocol.hh18OutputTraceError_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T16:33:59.392025+00:00
-- url     : https://prove2.me/submissions/00d3c96c-a4d9-46b5-90d2-7822cc65d1bd

import Definitions.hex_99.hex_14.Def_QEC_Distillation_LowOverheadProtocol_Core_PhysicalTypes
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_7c.hex_00.Def_QEC_Distillation_LowOverheadProtocol_Core_Decoder
import Theorems.hex_b7.hex_2b.Thm_QEC_Semantics_traceNorm_nonneg


set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Protocol
open Coding Semantics
open Coding.PauliSymplectic
open Semantics.Qubit
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
namespace QEC.Distillation.HH18Protocol
theorem _root_.solution
    (rho sigma : DensityOperator LogicalRegister) :
    0 ≤ hh18OutputTraceError rho sigma :=
  traceNorm_nonneg _
end QEC.Distillation.HH18Protocol
