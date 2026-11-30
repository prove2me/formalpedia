-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.encodedQubits_le_siteCount_mul_log_uniformDimension_of_positive_measurementDistance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T08:42:24.568769+00:00
-- url     : https://prove2.me/submissions/1218b0b5-83b3-4d68-a3b0-f23307105d0c

import Definitions.hex_3f.hex_82.Def_QEC_Bounds_GeometricLocalityTradeoff_BlockRecursion
import Definitions.hex_2f.hex_7f.Def_QEC_Bounds_BPTSeparatedUnion
import Definitions.hex_c1.hex_38.Def_QEC_Bounds_GeometricLocalityTradeoff_SquarePartition
import Theorems.hex_9c.hex_41.Thm_QEC_Bounds_BPTSquareLattice_mem_rectangle_iff
import Theorems.hex_d8.hex_b1.Thm_QEC_Bounds_BPTSquareLattice_CoordinateRangeSeparated_symm
import Theorems.hex_88.hex_97.Thm_QEC_Bounds_BPTCommutingProjectorModel_empty_regionErasureRecoverable_of_positive_measurementDistance
import Theorems.hex_07.hex_68.Thm_QEC_Bounds_BPTCommutingProjectorModel_isotypicSectorBlockTransportLeft_toLinearEquiv_apply_tmul_of_apply_eq
import Theorems.hex_b2.hex_91.Thm_QEC_Bounds_BPTCommutingProjectorModel_jointBCSectorEmbeddingLeft_apply_tmul
import Theorems.hex_13.hex_8e.Thm_QEC_Bounds_BPTCommutingProjectorModel_jointBCSectorEmbeddingRight_apply_tmul
import Theorems.hex_36.hex_63.Thm_QEC_Bounds_BPTCommutingProjectorModel_mem_regionSubsystem_selected_iff
import Theorems.hex_3b.hex_33.Thm_QEC_Bounds_BPTCommutingProjectorModel_productBlockRegrouping_apply_tmul
import Theorems.hex_0f.hex_89.Thm_QEC_Bounds_BPTCommutingProjectorModel_productBlockRegrouping_apply_tmul_tmul
import Theorems.hex_e0.hex_d2.Thm_QEC_Bounds_BPTCommutingProjectorModel_regionSubsystem_selected
import Theorems.hex_a1.hex_d9.Thm_QEC_Bounds_BPTEntropy_bpt_encodedQubits_le_complement_log_dimensions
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
import Theorems.hex_68.hex_25.Thm_QEC_Semantics_QuditSubsystem_sum_log_selectedDimensions_le_card_mul_log_uniformDimension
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


attribute [local simp] QEC.Bounds.BPTSquareLattice.mem_rectangle_iff

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open Semantics
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
namespace QEC.Bounds.BPTCommutingProjectorModel
theorem _root_.solution
    (M : BPTCommutingProjectorModel L kappa)
    (parameter : BPTCommutingProjectorModel.EncodedQubitParameter M)
    (distance : Nat) (hDistance : QuditSubsystem.BPTMeasurementDistance M.codeSpace distance)
    (hpositive : 0 < distance) :
    (parameter.encodedQubits : Real) ≤
      (L.lattice.siteCount : Real) * Real.logb 2 (L.uniformDimensionBound : Real) := by
  let Empty : Finset L.Site := ∅
  let Full : Finset L.Site := Finset.univ
  let U := _root_.QEC.Bounds.BPTEntropy.QuditSubsystem.unionSubsystem
    (M.regionSubsystem Empty) (M.regionSubsystem Empty)
  have hempty : M.RegionErasureRecoverable Empty := by
    change M.RegionErasureRecoverable ∅
    exact M.empty_regionErasureRecoverable_of_positive_measurementDistance
      distance hDistance hpositive
  rcases hempty with ⟨recovery, hcorrect⟩
  let e : {site : L.Site // site ∈ Full} ≃ U.ComplementCoordinates :=
    Equiv.subtypeEquivRight fun site => by
      change site ∈ Full ↔ site ∉ Empty ∪ Empty
      simp [Full, Empty]
  have hentropy := BPTEntropy.bpt_encodedQubits_le_complement_log_dimensions M parameter
    Empty Empty (by simpa [Empty]) recovery hcorrect recovery hcorrect
  have hsumSubtype : (∑ site : U.ComplementCoordinates,
      Real.logb 2 (L.localDimension site : Real)) =
      ∑ site : {site : L.Site // site ∈ Full},
        Real.logb 2 (L.localDimension site : Real) := by
    symm
    exact Equiv.sum_comp e (fun site => Real.logb 2 (L.localDimension site : Real))
  have hsubtypeSum : (∑ site : {site : L.Site // site ∈ Full},
      Real.logb 2 (L.localDimension site : Real)) =
      ∑ site ∈ Full, Real.logb 2 (L.localDimension site : Real) := by
    exact (Finset.sum_subtype Full (fun _ => Iff.rfl)
      (fun site => Real.logb 2 (L.localDimension site : Real))).symm
  have hsum : (∑ site : U.ComplementCoordinates,
      Real.logb 2 (L.localDimension site : Real)) =
      ∑ site ∈ Full, Real.logb 2 (L.localDimension site : Real) :=
    hsumSubtype.trans hsubtypeSum
  have huniform : (∑ site ∈ Full, Real.logb 2 (L.localDimension site : Real)) ≤
      (Full.card : Real) * Real.logb 2 (L.uniformDimensionBound : Real) := by
    have hselected := (M.regionSubsystem Full).sum_log_selectedDimensions_le_card_mul_log_uniformDimension
      L.localDimension_positive L.uniformDimensionBound
        (fun site _ => L.localDimension_le_uniform site)
    simpa only [M.regionSubsystem_selected] using hselected
  have hfullCard : Full.card = L.lattice.siteCount := by
    simp [Full, BPTSquareLattice.siteCount]
  calc
    (parameter.encodedQubits : Real) ≤ ∑ site : U.ComplementCoordinates,
        Real.logb 2 (L.localDimension site : Real) := by
      simpa [Empty, U] using hentropy
    _ = ∑ site ∈ Full, Real.logb 2 (L.localDimension site : Real) := hsum
    _ ≤ (Full.card : Real) * Real.logb 2 (L.uniformDimensionBound : Real) := huniform
    _ = (L.lattice.siteCount : Real) * Real.logb 2 (L.uniformDimensionBound : Real) := by
      rw [hfullCard]
end QEC.Bounds.BPTCommutingProjectorModel
