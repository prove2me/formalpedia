-- Prove2me | solution 2 for QEC.Distillation.OneQubitMagic.sourceTAttempt_resource_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:10:44.81927+00:00
-- url     : https://prove2.me/submissions/7f852621-fa64-445c-86ad-e474e265e3e3

import Definitions.hex_bd.hex_46.Def_QEC_Distillation_Universality_OneQubitMagic
import Definitions.hex_5a.hex_13.Def_QEC_Distillation_Core_MagicStateProtocol
import Definitions.hex_c2.hex_bd.Def_QEC_Distillation_TwoQubitOperations_Core
import Definitions.hex_72.hex_db.Def_QEC_Distillation_Universality_TResourcePhase
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open Semantics Semantics.Qubit
open TwoQubit
open scoped InnerProductSpace TensorProduct
theorem solution : sourceTAttempt.resourceCount = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
