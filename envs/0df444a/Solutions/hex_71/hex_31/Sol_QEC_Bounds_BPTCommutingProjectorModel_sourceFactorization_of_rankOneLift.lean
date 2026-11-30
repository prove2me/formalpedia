-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.sourceFactorization_of_rankOneLift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T18:20:52.637187+00:00
-- url     : https://prove2.me/submissions/83b66478-99f4-4f76-899f-b5d27ab61ed5

import Definitions.hex_db.hex_67.Def_QEC_Bounds_BPTDisentangling_Assembly_AssemblyTransport
import Definitions.hex_b3.hex_b1.Def_QEC_Bounds_BPTDisentangling_SeparatedUnionBridge
import Theorems.hex_a6.hex_81.Thm_QEC_Bounds_BPTCommutingProjectorModel_rankOneTensor_sourceFactorization
import Theorems.hex_07.hex_68.Thm_QEC_Bounds_BPTCommutingProjectorModel_isotypicSectorBlockTransportLeft_toLinearEquiv_apply_tmul_of_apply_eq
import Theorems.hex_b2.hex_91.Thm_QEC_Bounds_BPTCommutingProjectorModel_jointBCSectorEmbeddingLeft_apply_tmul
import Theorems.hex_13.hex_8e.Thm_QEC_Bounds_BPTCommutingProjectorModel_jointBCSectorEmbeddingRight_apply_tmul
import Theorems.hex_36.hex_63.Thm_QEC_Bounds_BPTCommutingProjectorModel_mem_regionSubsystem_selected_iff
import Theorems.hex_3b.hex_33.Thm_QEC_Bounds_BPTCommutingProjectorModel_productBlockRegrouping_apply_tmul
import Theorems.hex_0f.hex_89.Thm_QEC_Bounds_BPTCommutingProjectorModel_productBlockRegrouping_apply_tmul_tmul
import Theorems.hex_e0.hex_d2.Thm_QEC_Bounds_BPTCommutingProjectorModel_regionSubsystem_selected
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
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.isotypicSectorBlockTransportLeft_toLinearEquiv_apply_tmul_of_apply_eq
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.jointBCSectorEmbeddingLeft_apply_tmul
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.jointBCSectorEmbeddingRight_apply_tmul
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.mem_regionSubsystem_selected_iff
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.productBlockRegrouping_apply_tmul
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.productBlockRegrouping_apply_tmul_tmul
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
open QEC.Bounds.BPTCommutingProjectorModel
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u
namespace QEC.Bounds.BPTCommutingProjectorModel
theorem _root_.solution
    {H K X : Type u} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [Semantics.FiniteQuantumSystem H] [NormedAddCommGroup K]
    [InnerProductSpace Complex K] [Semantics.FiniteQuantumSystem K]
    [NormedAddCommGroup X] [InnerProductSpace Complex X] [Semantics.FiniteQuantumSystem X]
    (embedding : Semantics.CompositeSystem H K →ₗ[Complex] X)
    (phi : H) (hphi : ‖phi‖ = 1) (Q : Semantics.Operator K)
    (leftAmbient rightAmbient : Semantics.Operator X)
    (leftLocal : Semantics.Operator H) (rightLocal : Semantics.Operator K)
    (hisometry : (LinearMap.adjoint embedding).comp embedding =
      (1 : Semantics.Operator (Semantics.CompositeSystem H K)))
    (hleft : (LinearMap.adjoint embedding).comp (leftAmbient.comp embedding) =
      TensorProduct.map leftLocal (1 : Semantics.Operator K))
    (hright : rightAmbient.comp embedding = embedding.comp
      (TensorProduct.map (1 : Semantics.Operator H) rightLocal)) :
    let rankOne := (InnerProductSpace.rankOne Complex phi phi).toLinearMap
    let productProjector := TensorProduct.map rankOne Q
    let liftedProjector := embedding.comp (productProjector.comp (LinearMap.adjoint embedding))
    liftedProjector * leftAmbient * rightAmbient * liftedProjector =
      (inner Complex phi (leftLocal phi)) •
        (liftedProjector * rightAmbient * liftedProjector) := by
  dsimp
  let rankOne := (InnerProductSpace.rankOne Complex phi phi).toLinearMap
  let productProjector := TensorProduct.map rankOne Q
  have hproduct := rankOneTensor_sourceFactorization phi hphi Q leftLocal rightLocal
  let rightTensor := TensorProduct.map (1 : Semantics.Operator H) rightLocal
  have hisometry_apply (vector : Semantics.CompositeSystem H K) :
      (LinearMap.adjoint embedding) (embedding vector) = vector := by
    have h := congrArg (fun map : Semantics.Operator (Semantics.CompositeSystem H K) =>
      map vector) hisometry
    simpa [LinearMap.comp_apply] using h
  have hright_apply (vector : Semantics.CompositeSystem H K) :
      rightAmbient (embedding vector) = embedding (rightTensor vector) := by
    have h := congrArg (fun map : Semantics.CompositeSystem H K →ₗ[Complex] X =>
      map vector) hright
    simpa [LinearMap.comp_apply] using h
  have hleft_apply (vector : Semantics.CompositeSystem H K) :
      (LinearMap.adjoint embedding) (leftAmbient (embedding vector)) =
        (TensorProduct.map leftLocal (1 : Semantics.Operator K)) vector := by
    have h := congrArg (fun map : Semantics.Operator (Semantics.CompositeSystem H K) =>
      map vector) hleft
    simpa [LinearMap.comp_apply] using h
  have hrightLift :
      embedding.comp ((productProjector * rightTensor * productProjector).comp
        (LinearMap.adjoint embedding)) =
          embedding.comp (productProjector.comp (LinearMap.adjoint embedding)) * rightAmbient *
          embedding.comp (productProjector.comp (LinearMap.adjoint embedding)) := by
    symm
    ext vector
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hright_apply, hisometry_apply]
  have hmiddle :
      embedding.comp (productProjector.comp (LinearMap.adjoint embedding)) * leftAmbient *
          rightAmbient * embedding.comp (productProjector.comp (LinearMap.adjoint embedding)) =
        embedding.comp
          ((productProjector * TensorProduct.map leftLocal (1 : Semantics.Operator K) *
            rightTensor * productProjector).comp (LinearMap.adjoint embedding)) := by
    ext vector
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hright_apply, hleft_apply]
  calc
    embedding.comp (productProjector.comp (LinearMap.adjoint embedding)) * leftAmbient *
          rightAmbient *
          embedding.comp (productProjector.comp (LinearMap.adjoint embedding)) =
        embedding.comp
          ((productProjector * TensorProduct.map leftLocal (1 : Semantics.Operator K) *
            rightTensor * productProjector).comp
            (LinearMap.adjoint embedding)) := hmiddle
    _ = embedding.comp
          (((inner Complex phi (leftLocal phi)) •
            (productProjector * TensorProduct.map
              (1 : Semantics.Operator H) rightLocal * productProjector)).comp
            (LinearMap.adjoint embedding)) := by
          congr 2
    _ = (inner Complex phi (leftLocal phi)) •
          (embedding.comp ((productProjector * rightTensor * productProjector).comp
            (LinearMap.adjoint embedding))) := by
          simp only [rightTensor, LinearMap.comp_smul, LinearMap.smul_comp]
    _ = (inner Complex phi (leftLocal phi)) •
          (embedding.comp (productProjector.comp (LinearMap.adjoint embedding)) * rightAmbient *
            embedding.comp (productProjector.comp (LinearMap.adjoint embedding))) := by
          rw [hrightLift]
end QEC.Bounds.BPTCommutingProjectorModel
