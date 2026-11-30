-- Prove2me | solution 1 for QEC.Bounds.BPTEntropy.leftMarginal_leftMarginal_eq_leftMarginal_leftMarginal_abcToBac
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T15:10:57.487792+00:00
-- url     : https://prove2.me/submissions/a14f7e5d-b877-433b-b674-99b79fa1fae0

import Definitions.hex_ef.hex_ef.Def_QEC_Bounds_GeometricLocalityTradeoff_Model
import Definitions.hex_f6.hex_bf.Def_QEC_Semantics_Entropy_Subadditivity
import Definitions.hex_f5.hex_96.Def_QEC_Semantics_ErrorCorrection_ReferenceDecoupling
import Definitions.hex_ab.hex_79.Def_QEC_Bounds_GeometricLocalityTradeoff_Entropy
import Theorems.hex_36.hex_63.Thm_QEC_Bounds_BPTCommutingProjectorModel_mem_regionSubsystem_selected_iff
import Theorems.hex_e0.hex_d2.Thm_QEC_Bounds_BPTCommutingProjectorModel_regionSubsystem_selected
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_eb.hex_ff.Thm_QEC_Semantics_DensityOperator_ext_toOperator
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
import Theorems.hex_d4.hex_69.Thm_QEC_Semantics_QuditSubsystem_conjOperator_rankOne
import Theorems.hex_60.hex_61.Thm_QEC_Semantics_QuditSubsystem_linearMap_ext_of_rankOne_basis
import Theorems.hex_1c.hex_93.Thm_QEC_Semantics_QuditSubsystem_partialTraceRightRaw_rankOne_tmul
import Theorems.hex_0d.hex_8d.Thm_QEC_Semantics_QuditSubsystem_registerFactorizationWithReference_apply_tmul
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
open scoped TensorProduct
open QEC.Bounds.BPTEntropy
open Semantics
open Semantics.DensityOperator
universe u
namespace QEC.Bounds.BPTEntropy
theorem _root_.solution
    (A B C : Type u)
    [NormedAddCommGroup A] [InnerProductSpace Complex A] [FiniteQuantumSystem A]
    [NormedAddCommGroup B] [InnerProductSpace Complex B] [FiniteQuantumSystem B]
    [NormedAddCommGroup C] [InnerProductSpace Complex C] [FiniteQuantumSystem C]
    (rho : DensityOperator (CompositeSystem A (CompositeSystem B C))) :
    leftMarginal (leftMarginal rho) =
      leftMarginal (leftMarginal ((abcToBac A B C).conjDensity rho)) := by
  apply DensityOperator.ext_toOperator
  let bA := stdOrthonormalBasis Complex A
  let bB := stdOrthonormalBasis Complex B
  let bC := stdOrthonormalBasis Complex C
  let basis := bA.tensorProduct (bB.tensorProduct bC)
  let Phi : Operator (CompositeSystem A (CompositeSystem B C)) →ₗ[Complex]
      Operator C :=
    (partialTraceRightRaw C B).comp
      ((tensorSwap B C).conjOperatorLinearMap.comp
        ((partialTraceRightRaw (CompositeSystem B C) A).comp
          (tensorSwap A (CompositeSystem B C)).conjOperatorLinearMap))
  let Psi : Operator (CompositeSystem A (CompositeSystem B C)) →ₗ[Complex]
      Operator C :=
    (partialTraceRightRaw C A).comp
      ((tensorSwap A C).conjOperatorLinearMap.comp
        ((partialTraceRightRaw (CompositeSystem A C) B).comp
          ((tensorSwap B (CompositeSystem A C)).conjOperatorLinearMap.comp
            (abcToBac A B C).conjOperatorLinearMap)))
  have hmaps : Phi = Psi := by
    apply QuditSubsystem.linearMap_ext_of_rankOne_basis basis Phi Psi
    rintro ⟨i, ⟨j, k⟩⟩ ⟨i', ⟨j', k'⟩⟩
    simp only [Phi, Psi, LinearMap.comp_apply, basis,
      OrthonormalBasis.tensorProduct_apply']
    change partialTraceRightRaw C B
        ((tensorSwap B C).conjOperator
          (partialTraceRightRaw (CompositeSystem B C) A
            ((tensorSwap A (CompositeSystem B C)).conjOperator
              (InnerProductSpace.rankOne Complex
                ((bA i) ⊗ₜ[Complex] ((bB j) ⊗ₜ[Complex] (bC k)))
                ((bA i') ⊗ₜ[Complex] ((bB j') ⊗ₜ[Complex] (bC k')))).toLinearMap))) =
      partialTraceRightRaw C A
        ((tensorSwap A C).conjOperator
          (partialTraceRightRaw (CompositeSystem A C) B
            ((tensorSwap B (CompositeSystem A C)).conjOperator
              ((abcToBac A B C).conjOperator
                (InnerProductSpace.rankOne Complex
                  ((bA i) ⊗ₜ[Complex] ((bB j) ⊗ₜ[Complex] (bC k)))
                  ((bA i') ⊗ₜ[Complex] ((bB j') ⊗ₜ[Complex] (bC k')))).toLinearMap))))
    rw [QuditSubsystem.conjOperator_rankOne]
    simp only [tensorSwap_apply_tmul]
    rw [QuditSubsystem.partialTraceRightRaw_rankOne_tmul]
    simp only [← UnitaryTransport.conjOperatorLinearMap_apply]
    rw [map_smul]
    simp only [UnitaryTransport.conjOperatorLinearMap_apply]
    rw [QuditSubsystem.conjOperator_rankOne]
    simp only [tensorSwap_apply_tmul]
    rw [map_smul]
    rw [QuditSubsystem.partialTraceRightRaw_rankOne_tmul]
    rw [QuditSubsystem.conjOperator_rankOne]
    simp only [abcToBac_apply_tmul]
    rw [QuditSubsystem.conjOperator_rankOne]
    simp only [tensorSwap_apply_tmul]
    rw [QuditSubsystem.partialTraceRightRaw_rankOne_tmul]
    simp only [← UnitaryTransport.conjOperatorLinearMap_apply]
    rw [map_smul]
    simp only [UnitaryTransport.conjOperatorLinearMap_apply]
    rw [QuditSubsystem.conjOperator_rankOne]
    simp only [tensorSwap_apply_tmul]
    rw [map_smul]
    rw [QuditSubsystem.partialTraceRightRaw_rankOne_tmul]
    simp [smul_smul, mul_comm]
  exact LinearMap.congr_fun hmaps rho.toOperator
end QEC.Bounds.BPTEntropy
