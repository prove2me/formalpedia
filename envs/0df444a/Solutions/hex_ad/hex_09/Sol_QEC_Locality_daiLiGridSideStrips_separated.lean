-- Prove2me | solution 1 for QEC.Locality.daiLiGridSideStrips_separated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T13:14:26.462615+00:00
-- url     : https://prove2.me/submissions/60206134-edd0-49cd-858e-c48432f6387f

import Definitions.hex_81.hex_a3.Def_QEC_Locality_CorrectablePartition_SmallBoundary
import Definitions.hex_cf.hex_3f.Def_QEC_Locality_OptimalTradeoff_BadSquareSubdivision
import Definitions.hex_43.hex_a7.Def_QEC_Locality_OptimalTradeoff_CorrectablePartition
import Theorems.hex_02.hex_ca.Thm_QEC_Locality_mem_daiLiBadGridCells_iff
import Theorems.hex_e1.hex_5c.Thm_QEC_Locality_le_distance_of_le_abs_coordinate_x
import Theorems.hex_24.hex_c9.Thm_QEC_Locality_le_distance_of_le_abs_coordinate_y
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_c0.hex_85.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_interactionLength_sym2_mk
import Theorems.hex_45.hex_cc.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_63.hex_5a.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_diag_not_mem_fixedGeneratorInteractions
import Theorems.hex_9e.hex_ab.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
import Theorems.hex_1f.hex_70.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_35.hex_29.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridCellQubits_iff
import Theorems.hex_96.hex_14.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridOccupiedCells_iff
import Theorems.hex_27.hex_68.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_qubitsInRectangle_iff
import Theorems.hex_78.hex_fd.Thm_QEC_Locality_centeredRectangleClippedGrowthRadius_zero
import Theorems.hex_43.hex_40.Thm_QEC_Locality_mem_centeredRectangleQubits_iff
import Theorems.hex_b8.hex_cf.Thm_QEC_Locality_mem_longInteractionEndpointQubits_iff
import Theorems.hex_7a.hex_45.Thm_QEC_Locality_mem_longNeighborsOf_iff
import Theorems.hex_3d.hex_e8.Thm_QEC_Locality_mem_squareQubits_iff
import Theorems.hex_c9.hex_3a.Thm_QEC_Locality_squareGrowthRadius_succ_sub
import Theorems.hex_11.hex_7e.Thm_QEC_Locality_squareGrowthRadius_zero
import Theorems.hex_81.hex_5a.Thm_QEC_QLDPC_CheckIncidence_mem_checkSupport
import Theorems.hex_70.hex_b2.Thm_QEC_QLDPC_CheckIncidence_mem_variableSupport
import Theorems.hex_6f.hex_d0.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_checkSupport_inl
import Theorems.hex_56.hex_1b.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_checkSupport_inr
import Theorems.hex_60.hex_55.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_incident_inl
import Theorems.hex_d6.hex_a3.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_incident_inr
import Theorems.hex_de.hex_26.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_eq_checkSupport
import Theorems.hex_5f.hex_32.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_inl
import Theorems.hex_e8.hex_fb.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_inr
import Theorems.hex_65.hex_ff.Thm_QEC_QLDPC_chainComplexCSSRowCheck_weight_inl
import Theorems.hex_60.hex_4a.Thm_QEC_QLDPC_chainComplexCSSRowCheck_weight_inr
import Theorems.hex_3e.hex_35.Thm_QEC_QLDPC_mem_chainComplexCSSRowChecks
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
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
import Theorems.hex_58.hex_f5.Thm_QEC_Semantics_QuditSubsystem_replacementFactorizedKraus_operator
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.interactionLength_sym2_mk
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_diag_not_mem_fixedGeneratorInteractions
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_gridCellQubits_iff
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_gridOccupiedCells_iff
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_qubitsInRectangle_iff
attribute [local simp] QEC.Locality.centeredRectangleClippedGrowthRadius_zero
attribute [local simp] QEC.Locality.mem_centeredRectangleQubits_iff
attribute [local simp] QEC.Locality.mem_longInteractionEndpointQubits_iff
attribute [local simp] QEC.Locality.mem_longNeighborsOf_iff
attribute [local simp] QEC.Locality.mem_squareQubits_iff
attribute [local simp] QEC.Locality.squareGrowthRadius_succ_sub
attribute [local simp] QEC.Locality.squareGrowthRadius_zero
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_checkSupport
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_variableSupport
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_checkSupport_inl
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_checkSupport_inr
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_incident_inl
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_incident_inr
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_eq_checkSupport
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_inl
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_inr
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_weight_inl
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_weight_inr
attribute [local simp] QEC.QLDPC.mem_chainComplexCSSRowChecks
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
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
attribute [local simp] QEC.Semantics.QuditSubsystem.replacementFactorizedKraus_operator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


attribute [local simp] QEC.Locality.mem_daiLiBadGridCells_iff

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open QEC QEC.Locality
open QEC Semantics Coding PauliSymplectic
open Coding.StabilizerCode
open Coding.StabilizerCode.BinaryStabilizerPresentation
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {κ : Type v} [Fintype κ]
attribute [local instance] QEC.Locality.instClassicalDecidableCorrectable
namespace QEC.Locality
theorem _root_.solution
    (embedding : UnitSeparatedEmbedding2D ι) {w ell : ℝ}
    (hEll : 0 ≤ ell) (hWidth : 4 * ell ≤ w) (origin : ℝ × ℝ)
    (side other : DaiLiGridSideIndex) (hne : side ≠ other)
    {p q : ι}
    (hp : p ∈ daiLiGridSideStripQubits embedding w ell (2 * ell) origin side)
    (hq : q ∈ daiLiGridSideStripQubits embedding w ell (2 * ell) origin other) :
    ell ≤ embedding.distance p q := by
  rcases side with ⟨i, j, b⟩
  rcases other with ⟨i', j', b'⟩
  have hw0 : 0 ≤ w := by nlinarith
  cases b <;> cases b'
  · -- horizontal / horizontal
    simp [daiLiGridSideStripQubits] at hp hq
    by_cases hj : j = j'
    · subst j'
      have hi : i ≠ i' := by
        intro hi
        apply hne
        simp [hi]
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hInt : i + 1 ≤ i' := by omega
        have hReal : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hInt
        have hMul := mul_le_mul_of_nonneg_right hReal hw0
        apply le_distance_of_le_abs_coordinate_x embedding
        rw [le_abs]
        right
        nlinarith [hp.1.2, hq.1.1, hMul]
      · have hInt : i' + 1 ≤ i := by omega
        have hReal : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hInt
        have hMul := mul_le_mul_of_nonneg_right hReal hw0
        apply le_distance_of_le_abs_coordinate_x embedding
        rw [le_abs]
        left
        nlinarith [hp.1.1, hq.1.2, hMul]

    · rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hInt : j + 1 ≤ j' := by omega
        have hReal : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hInt
        have hMul := mul_le_mul_of_nonneg_right hReal hw0
        apply le_distance_of_le_abs_coordinate_y embedding
        rw [le_abs]
        right
        nlinarith [hp.2.2, hq.2.1, hMul]
      · have hInt : j' + 1 ≤ j := by omega
        have hReal : (j' : ℝ) + 1 ≤ j := by exact_mod_cast hInt
        have hMul := mul_le_mul_of_nonneg_right hReal hw0
        apply le_distance_of_le_abs_coordinate_y embedding
        rw [le_abs]
        left
        nlinarith [hp.2.1, hq.2.2, hMul]
  · -- horizontal / vertical
    simp [daiLiGridSideStripQubits] at hp hq
    by_cases hi : i ≤ i'
    · by_cases hiEq : i = i'
      · subst i'
        apply le_distance_of_le_abs_coordinate_x embedding
        rw [le_abs]
        left
        nlinarith [hp.1.1, hq.1.2]
      · have hInt : i + 1 ≤ i' := by omega
        have hReal : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hInt
        have hMul := mul_le_mul_of_nonneg_right hReal hw0
        apply le_distance_of_le_abs_coordinate_x embedding
        rw [le_abs]
        right
        nlinarith [hp.1.2, hq.1.1, hMul]
    · have hInt : i' + 1 ≤ i := by omega
      have hReal : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hInt
      have hMul := mul_le_mul_of_nonneg_right hReal hw0
      apply le_distance_of_le_abs_coordinate_x embedding
      rw [le_abs]
      left
      nlinarith [hp.1.1, hq.1.2, hMul]
  · -- vertical / horizontal
    simp [daiLiGridSideStripQubits] at hp hq
    by_cases hi : i ≤ i'
    · have hReal : (i : ℝ) ≤ i' := by exact_mod_cast hi
      have hMul := mul_le_mul_of_nonneg_right hReal hw0
      apply le_distance_of_le_abs_coordinate_x embedding
      rw [le_abs]
      right
      nlinarith [hp.1.2, hq.1.1, hMul]
    · have hInt : i' + 1 ≤ i := by omega
      have hReal : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hInt
      have hMul := mul_le_mul_of_nonneg_right hReal hw0
      apply le_distance_of_le_abs_coordinate_x embedding
      rw [le_abs]
      left
      nlinarith [hp.1.1, hq.1.2, hMul]
  · -- vertical / vertical
    simp [daiLiGridSideStripQubits] at hp hq
    by_cases hi : i = i'
    · subst i'
      have hj : j ≠ j' := by
        intro hj
        apply hne
        simp [hj]
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hInt : j + 1 ≤ j' := by omega
        have hReal : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hInt
        have hMul := mul_le_mul_of_nonneg_right hReal hw0
        apply le_distance_of_le_abs_coordinate_y embedding
        rw [le_abs]
        right
        nlinarith [hp.2.2, hq.2.1, hMul]
      · have hInt : j' + 1 ≤ j := by omega
        have hReal : (j' : ℝ) + 1 ≤ j := by exact_mod_cast hInt
        have hMul := mul_le_mul_of_nonneg_right hReal hw0
        apply le_distance_of_le_abs_coordinate_y embedding
        rw [le_abs]
        left
        nlinarith [hp.2.1, hq.2.2, hMul]
    · rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hInt : i + 1 ≤ i' := by omega
        have hReal : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hInt
        have hMul := mul_le_mul_of_nonneg_right hReal hw0
        apply le_distance_of_le_abs_coordinate_x embedding
        rw [le_abs]
        right
        nlinarith [hp.1.2, hq.1.1, hMul]
      · have hInt : i' + 1 ≤ i := by omega
        have hReal : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hInt
        have hMul := mul_le_mul_of_nonneg_right hReal hw0
        apply le_distance_of_le_abs_coordinate_x embedding
        rw [le_abs]
        left
        nlinarith [hp.1.1, hq.1.2, hMul]
end QEC.Locality
