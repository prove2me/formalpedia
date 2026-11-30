-- Prove2me | solution 1 for QEC.Distillation.BK05T.tZero_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T14:29:23.525993+00:00
-- url     : https://prove2.me/submissions/14d2c709-d8ce-4e15-b912-dcb489a9f5d5

import Definitions.hex_bd.hex_46.Def_QEC_Distillation_Universality_OneQubitMagic
import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Definitions.hex_a0.hex_af.Def_QEC_Semantics_Entropy_Convexity
import Definitions.hex_65.hex_e7.Def_QEC_Semantics_Instruments_Core
import Definitions.hex_15.hex_75.Def_QEC_Distillation_FiveQubitT_Input
import Theorems.hex_ef.hex_96.Thm_QEC_Distillation_OneQubitMagic_tProjector_isSymmetricProjection


set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK05T
open Semantics Semantics.Qubit
open OneQubitMagic
open scoped BigOperators
namespace QEC.Distillation.BK05T
theorem _root_.solution : tZero.toOperator * tZero.toOperator = tZero.toOperator := by
  change tProjector tZeroDirection * tProjector tZeroDirection =
    tProjector tZeroDirection
  exact (tProjector_isSymmetricProjection tZeroDirection).1
end QEC.Distillation.BK05T
