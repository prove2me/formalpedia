-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.left_factor_scalar_compression_of_tensor_block
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T15:06:29.648241+00:00
-- url     : https://prove2.me/submissions/5e698eb3-fd6f-4295-8d78-91a66701f957

import Definitions.hex_82.hex_9a.Def_QEC_Bounds_BPTDisentangling_SecondCut_ScalarTransport
import Definitions.hex_85.hex_20.Def_QEC_Bounds_BPTDisentangling_SecondCut_TensorFactor
import Theorems.hex_36.hex_63.Thm_QEC_Bounds_BPTCommutingProjectorModel_mem_regionSubsystem_selected_iff
import Theorems.hex_e0.hex_d2.Thm_QEC_Bounds_BPTCommutingProjectorModel_regionSubsystem_selected
import Theorems.hex_aa.hex_de.Thm_QEC_Bounds_BPTCommutingProjectorModel_tmul_left_eq_of_tmul_right_eq_of_ne_zero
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
    {H K S : Type u} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [Semantics.FiniteQuantumSystem H] [NormedAddCommGroup K]
    [InnerProductSpace Complex K] [Semantics.FiniteQuantumSystem K]
    [NormedAddCommGroup S] [InnerProductSpace Complex S]
    [Semantics.FiniteQuantumSystem S]
    (T : Semantics.UnitaryTransport S (Semantics.CompositeSystem H K))
    (P : Semantics.Operator H) (Q : Semantics.Operator K)
    (R L : Semantics.Operator S) (X : Semantics.Operator H) (scalar : Complex)
    (hblock : T.conjOperator R = TensorProduct.map P Q)
    (hQidem : Q * Q = Q) (hQ0 : Q ≠ 0)
    (hscalar : R * L * R = scalar • R)
    (hprobe : T.conjOperator L =
      TensorProduct.map X (1 : Semantics.Operator K)) :
    P * X * P = scalar • P := by
  have htarget :
      TensorProduct.map P Q * TensorProduct.map X (1 : Semantics.Operator K) *
          TensorProduct.map P Q = scalar • TensorProduct.map P Q := by
    calc
      TensorProduct.map P Q * TensorProduct.map X (1 : Semantics.Operator K) *
          TensorProduct.map P Q =
          T.conjOperator R * T.conjOperator L * T.conjOperator R := by
            rw [hblock, hprobe]
      _ = T.conjOperator (R * L * R) := by
        rw [Semantics.UnitaryTransport.conjOperator_mul,
          Semantics.UnitaryTransport.conjOperator_mul]
      _ = T.conjOperator (scalar • R) := congrArg T.conjOperator hscalar
      _ = scalar • T.conjOperator R :=
        T.conjOperatorLinearMap.map_smul scalar R
      _ = scalar • TensorProduct.map P Q := by rw [hblock]
  have hcombined : TensorProduct.map (P * X * P) Q =
      TensorProduct.map (scalar • P) Q := by
    calc
      TensorProduct.map (P * X * P) Q =
          TensorProduct.map P Q * TensorProduct.map X (1 : Semantics.Operator K) *
            TensorProduct.map P Q := by
              rw [← TensorProduct.map_mul, ← TensorProduct.map_mul]
              simp only [mul_one, hQidem]
      _ = scalar • TensorProduct.map P Q := htarget
      _ = TensorProduct.map (scalar • P) Q := by
        rw [TensorProduct.map_smul_left]
  obtain ⟨qvector, hqvector⟩ := DFunLike.ne_iff.mp hQ0
  apply LinearMap.ext
  intro vector
  apply tmul_left_eq_of_tmul_right_eq_of_ne_zero (Q qvector) hqvector
  have happly := congrArg (fun operator => operator (vector ⊗ₜ[Complex] qvector)) hcombined
  simpa only [TensorProduct.map_tmul, LinearMap.smul_apply] using happly
end QEC.Bounds.BPTCommutingProjectorModel
