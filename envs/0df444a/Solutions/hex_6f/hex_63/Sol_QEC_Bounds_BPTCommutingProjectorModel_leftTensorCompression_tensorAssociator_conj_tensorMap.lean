-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.leftTensorCompression_tensorAssociator_conj_tensorMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T15:08:56.289478+00:00
-- url     : https://prove2.me/submissions/7ee5dfd6-efcd-4037-b8dc-9e67ec297a06

import Definitions.hex_bb.hex_a5.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_ExternalResidual
import Definitions.hex_00.hex_75.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_Tensor
import Theorems.hex_4a.hex_e5.Thm_QEC_Bounds_BPTCommutingProjectorModel_adjoint_overlapLeftEmbedding_comp_tensorAssociatorUnitary
import Theorems.hex_36.hex_63.Thm_QEC_Bounds_BPTCommutingProjectorModel_mem_regionSubsystem_selected_iff
import Theorems.hex_e0.hex_d2.Thm_QEC_Bounds_BPTCommutingProjectorModel_regionSubsystem_selected
import Theorems.hex_43.hex_80.Thm_QEC_Bounds_BPTCommutingProjectorModel_tensorAssociatorUnitary_symm_comp_overlapLeftEmbedding
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_34.hex_06.Thm_QEC_Semantics_DensityOperator_tensorDensity_toOperator
import Theorems.hex_74.hex_6e.Thm_QEC_Semantics_FiniteMatrixEntropy_log2Matrix_apply
import Theorems.hex_90.hex_7a.Thm_QEC_Semantics_FiniteMatrixEntropy_logMatrix_apply
import Theorems.hex_e1.hex_98.Thm_QEC_Semantics_FiniteSubsystem_card_complementCoordinates
import Theorems.hex_9a.hex_13.Thm_QEC_Semantics_FiniteSubsystem_card_selectedCoordinates
import Theorems.hex_0f.hex_78.Thm_QEC_Semantics_FiniteSubsystem_extendLocal_apply_localEmbedding
import Theorems.hex_09.hex_f3.Thm_QEC_Semantics_FiniteSubsystem_localEmbedding_apply
import Theorems.hex_66.hex_50.Thm_QEC_Semantics_FiniteSubsystem_selectedPartialTrace_toLinearMap
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_0d.hex_8d.Thm_QEC_Semantics_QuditSubsystem_registerFactorizationWithReference_apply_tmul
import Theorems.hex_58.hex_f5.Thm_QEC_Semantics_QuditSubsystem_replacementFactorizedKraus_operator
import Theorems.hex_52.hex_8c.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceReordering_apply_tmul
import Theorems.hex_6c.hex_00.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceTransport_apply_tmul
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.mem_regionSubsystem_selected_iff
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.regionSubsystem_selected
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.tensorDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteMatrixEntropy.log2Matrix_apply
attribute [local simp] QEC.Semantics.FiniteMatrixEntropy.logMatrix_apply
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_complementCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_selectedCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.extendLocal_apply_localEmbedding
attribute [local simp] QEC.Semantics.FiniteSubsystem.localEmbedding_apply
attribute [local simp] QEC.Semantics.FiniteSubsystem.selectedPartialTrace_toLinearMap
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.QuditSubsystem.additionalRetainedFactorSwap_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.registerFactorizationWithReference_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.replacementFactorizedKraus_operator
attribute [local simp] QEC.Semantics.QuditSubsystem.selectedReferenceReordering_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.selectedReferenceTransport_apply_tmul
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator



set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
namespace QEC.Bounds.BPTCommutingProjectorModel
theorem _root_.solution
    {A W N : Type u}
    [NormedAddCommGroup A] [InnerProductSpace Complex A] [Semantics.FiniteQuantumSystem A]
    [NormedAddCommGroup W] [InnerProductSpace Complex W] [Semantics.FiniteQuantumSystem W]
    [NormedAddCommGroup N] [InnerProductSpace Complex N] [Semantics.FiniteQuantumSystem N]
    (eta : A) (P : Semantics.Operator (Semantics.CompositeSystem A W))
    (Q : Semantics.Operator N) :
    leftTensorCompression eta
      ((tensorAssociatorUnitary A W N).conjOperator (TensorProduct.map P Q)) =
      TensorProduct.map (leftTensorCompression eta P) Q := by
  unfold leftTensorCompression Semantics.UnitaryTransport.conjOperator
  change
    (LinearMap.adjoint (overlapLeftEmbedding A (Semantics.CompositeSystem W N) eta)).comp
        (((tensorAssociatorUnitary A W N).toLinearEquiv.toLinearMap.comp
          ((TensorProduct.map P Q).comp
            (tensorAssociatorUnitary A W N).toLinearEquiv.symm.toLinearMap)).comp
          (overlapLeftEmbedding A (Semantics.CompositeSystem W N) eta)) =
      TensorProduct.map
        ((LinearMap.adjoint (overlapLeftEmbedding A W eta)).comp
          (P.comp (overlapLeftEmbedding A W eta))) Q
  have hright :
      (tensorAssociatorUnitary A W N).toLinearEquiv.symm.toLinearMap.comp
        (overlapLeftEmbedding A (Semantics.CompositeSystem W N) eta) =
          TensorProduct.map (overlapLeftEmbedding A W eta) (1 : Semantics.Operator N) := by
    change (tensorAssociatorUnitary A W N).symm.toLinearEquiv.toLinearMap.comp
      (overlapLeftEmbedding A (Semantics.CompositeSystem W N) eta) = _
    exact tensorAssociatorUnitary_symm_comp_overlapLeftEmbedding A W N eta
  calc
    _ = ((LinearMap.adjoint (overlapLeftEmbedding A (Semantics.CompositeSystem W N) eta)).comp
          (tensorAssociatorUnitary A W N).toLinearEquiv.toLinearMap).comp
        ((TensorProduct.map P Q).comp
          ((tensorAssociatorUnitary A W N).toLinearEquiv.symm.toLinearMap.comp
            (overlapLeftEmbedding A (Semantics.CompositeSystem W N) eta))) := by
          simp only [LinearMap.comp_assoc]
    _ = (TensorProduct.map (LinearMap.adjoint (overlapLeftEmbedding A W eta))
          (1 : Semantics.Operator N)).comp
        ((TensorProduct.map P Q).comp
          (TensorProduct.map (overlapLeftEmbedding A W eta)
            (1 : Semantics.Operator N))) := by
          rw [adjoint_overlapLeftEmbedding_comp_tensorAssociatorUnitary A W N eta, hright]
    _ = TensorProduct.map
        ((LinearMap.adjoint (overlapLeftEmbedding A W eta)).comp
          (P.comp (overlapLeftEmbedding A W eta))) Q := by
          rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
          rfl
end QEC.Bounds.BPTCommutingProjectorModel
