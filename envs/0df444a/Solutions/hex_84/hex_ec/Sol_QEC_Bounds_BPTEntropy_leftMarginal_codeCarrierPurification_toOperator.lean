-- Prove2me | solution 1 for QEC.Bounds.BPTEntropy.leftMarginal_codeCarrierPurification_toOperator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T16:33:57.880649+00:00
-- url     : https://prove2.me/submissions/1c67fb27-e2bc-43c8-ac96-a1b543c9fce1

import Definitions.hex_ef.hex_ef.Def_QEC_Bounds_GeometricLocalityTradeoff_Model
import Definitions.hex_f6.hex_bf.Def_QEC_Semantics_Entropy_Subadditivity
import Definitions.hex_f5.hex_96.Def_QEC_Semantics_ErrorCorrection_ReferenceDecoupling
import Definitions.hex_ab.hex_79.Def_QEC_Bounds_GeometricLocalityTradeoff_Entropy
import Theorems.hex_3c.hex_5b.Thm_QEC_Bounds_BPTEntropy_tensorSwap_codeCarrierPurificationVector
import Theorems.hex_36.hex_63.Thm_QEC_Bounds_BPTCommutingProjectorModel_mem_regionSubsystem_selected_iff
import Theorems.hex_e0.hex_d2.Thm_QEC_Bounds_BPTCommutingProjectorModel_regionSubsystem_selected
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_b5.hex_b9.Thm_QEC_Semantics_DensityOperator_rankOne_sum_sum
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
theorem _root_.solution {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
    (C : QuantumCode H) (hdim : 0 < C.dimension) :
    (leftMarginal (pureDensity (codeCarrierPurificationVector C)
      (codeCarrierPurificationVector_normSq C hdim))).toOperator =
      ((C.dimension : Real)⁻¹ : Complex) • LinearMap.id := by
  let b : OrthonormalBasis (Fin C.dimension) Complex C.carrier :=
    stdOrthonormalBasis Complex C.carrier
  let e : Fin C.dimension → H := fun i => (b i : H)
  let a : Complex := Real.sqrt ((C.dimension : Real)⁻¹)
  change partialTraceRightRaw C.carrier H
    ((tensorSwap H C.carrier).conjOperator
      ((InnerProductSpace.rankOne Complex (codeCarrierPurificationVector C)
        (codeCarrierPurificationVector C)).toLinearMap)) = _
  rw [QuditSubsystem.conjOperator_rankOne]
  rw [tensorSwap_codeCarrierPurificationVector]
  change partialTraceRightRaw C.carrier H
    ((InnerProductSpace.rankOne Complex
      (∑ i, b i ⊗ₜ[Complex] (a • e i))
      (∑ j, b j ⊗ₜ[Complex] (a • e j))).toLinearMap) = _
  rw [rankOne_sum_sum]
  simp only [map_sum]
  simp_rw [QuditSubsystem.partialTraceRightRaw_rankOne_tmul]
  simp_rw [inner_smul_left, inner_smul_right]
  simp only [e]
  simp_rw [← C.carrier.coe_inner]
  simp only [b.inner_eq_ite]
  simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hscalar : (starRingEnd Complex) a * a = ((C.dimension : Real)⁻¹ : Complex) := by
    change star (Real.sqrt ((C.dimension : Real)⁻¹) : Complex) *
      (Real.sqrt ((C.dimension : Real)⁻¹) : Complex) = _
    rw [Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast (show Real.sqrt ((C.dimension : Real)⁻¹) *
        Real.sqrt ((C.dimension : Real)⁻¹) = (C.dimension : Real)⁻¹ by
      simpa [pow_two] using Real.sq_sqrt (inv_nonneg.mpr (by positivity)))
  rw [hscalar, ← Finset.smul_sum]
  congr 1
  simpa only [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.coe_id,
    Module.End.one_eq_id] using
    congrArg ContinuousLinearMap.toLinearMap b.sum_rankOne_eq_id
end QEC.Bounds.BPTEntropy
