-- Prove2me | solution 1 for QEC.Semantics.FiniteSubsystem.extendLocalToRegister_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:43:29.252203+00:00
-- url     : https://prove2.me/submissions/28c47be9-4ea0-4baa-9ee4-c16f05af08e1

import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
import Definitions.hex_ff.hex_7f.Def_QEC_Semantics_Core_SubsystemOperatorAlgebra
import Theorems.hex_57.hex_bc.Thm_QEC_Semantics_FiniteSubsystem_extendLocalToRegister_zero
import Theorems.hex_e1.hex_98.Thm_QEC_Semantics_FiniteSubsystem_card_complementCoordinates
import Theorems.hex_9a.hex_13.Thm_QEC_Semantics_FiniteSubsystem_card_selectedCoordinates
import Theorems.hex_0f.hex_78.Thm_QEC_Semantics_FiniteSubsystem_extendLocal_apply_localEmbedding
import Theorems.hex_09.hex_f3.Thm_QEC_Semantics_FiniteSubsystem_localEmbedding_apply
import Theorems.hex_66.hex_50.Thm_QEC_Semantics_FiniteSubsystem_selectedPartialTrace_toLinearMap
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_complementCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_selectedCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.extendLocal_apply_localEmbedding
attribute [local simp] QEC.Semantics.FiniteSubsystem.localEmbedding_apply
attribute [local simp] QEC.Semantics.FiniteSubsystem.selectedPartialTrace_toLinearMap
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


attribute [local simp] QEC.Semantics.FiniteSubsystem.extendLocalToRegister_zero
section
namespace QEC.Semantics.FiniteSubsystem
open scoped TensorProduct BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem extend_add (S : FiniteSubsystem ι) (A B : Operator S.selectedSystem) :
    S.extendLocal (A+B) = S.extendLocal A + S.extendLocal B := by
  apply TensorProduct.ext'
  intro x y
  simp [extendLocal, TensorProduct.add_tmul]
end
end QEC.Semantics.FiniteSubsystem
end

set_option autoImplicit false
open QEC QEC.Semantics QEC.Semantics.FiniteSubsystem
open scoped TensorProduct BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace QEC.Semantics.FiniteSubsystem
theorem _root_.solution (S : FiniteSubsystem ι) (A B : Operator S.selectedSystem) :
    S.extendLocalToRegister (A+B) = S.extendLocalToRegister A + S.extendLocalToRegister B := by
  rw [extendLocalToRegister, extend_add]
  ext x
  simp [extendLocalToRegister, UnitaryTransport.conjOperator]
end QEC.Semantics.FiniteSubsystem
