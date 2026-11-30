-- Prove2me | solution 1 for QEC.Locality.exists_erasureRecovery_daiLiKGeDBadRegionCore
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T14:25:01.444842+00:00
-- url     : https://prove2.me/submissions/50956692-b17e-4339-bcae-2bec061f7bbb

import Definitions.hex_81.hex_a3.Def_QEC_Locality_CorrectablePartition_SmallBoundary
import Definitions.hex_cf.hex_3f.Def_QEC_Locality_OptimalTradeoff_BadSquareSubdivision
import Definitions.hex_43.hex_a7.Def_QEC_Locality_OptimalTradeoff_CorrectablePartition
import Theorems.hex_02.hex_ca.Thm_QEC_Locality_mem_daiLiBadGridCells_iff
import Theorems.hex_d8.hex_7c.Thm_QEC_Locality_daiLiBadGridRectangle_horizontalSpan
import Theorems.hex_6b.hex_67.Thm_QEC_Locality_daiLiBadGridRectangle_verticalSpan_le
import Theorems.hex_4d.hex_66.Thm_QEC_Locality_exists_erasureRecovery_daiLiRectangle_of_piece_alternative
import Theorems.hex_c2.hex_04.Thm_QEC_Locality_mem_daiLiKGeDRegionCandidates_bad_iff
import Theorems.hex_ef.hex_20.Thm_QEC_Locality_daiLiKGeDRegionRectangle_bad_mem
import Theorems.hex_87.hex_10.Thm_QEC_Locality_daiLiKGeDRegionCore_subset_rectangle
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_c0.hex_85.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_interactionLength_sym2_mk
import Theorems.hex_45.hex_cc.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_63.hex_5a.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_diag_not_mem_fixedGeneratorInteractions
import Theorems.hex_9e.hex_ab.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
import Theorems.hex_1f.hex_70.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans
import Theorems.hex_35.hex_29.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridCellQubits_iff
import Theorems.hex_96.hex_14.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridOccupiedCells_iff
import Theorems.hex_27.hex_68.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_qubitsInRectangle_iff
import Theorems.hex_78.hex_fd.Thm_QEC_Locality_centeredRectangleClippedGrowthRadius_zero
import Theorems.hex_31.hex_d0.Thm_QEC_Locality_daiLiPhysicalGreedyRectangles_piece_properties
import Theorems.hex_1d.hex_8d.Thm_QEC_Locality_exists_erasureRecovery_of_finiteSubsystem_subset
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
    (P : StabilizerCode.BinaryStabilizerPresentation (ι := ι) (κ := κ))
    (embedding : UnitSeparatedEmbedding2D ι) (d : ℕ)
    (hDistance : StabilizerCode.SemanticStabilizerDistance P.code d)
    (threshold w ell : ℝ) (t : GridTranslation w)
    (atoms : (ℤ × ℤ) → List (ℝ × ℝ))
    (rectangles : (ℤ × ℤ) → List ((ℝ × ℝ) × (ℝ × ℝ)))
    (hAtoms : ∀ cell ∈ daiLiBadGridCells P embedding threshold d w (gridOrigin w t),
      DaiLiHorizontalAtomization (daiLiGlobalVerticalQubitSupport embedding) ell
        ((daiLiGridCellCenter w (gridOrigin w t) cell).2 - w / 2)
        ((daiLiGridCellCenter w (gridOrigin w t) cell).2 + w / 2) (atoms cell))
    (hRectangles : ∀ cell ∈ daiLiBadGridCells P embedding threshold d w (gridOrigin w t),
      rectangles cell = daiLiPhysicalGreedyRectangles P embedding threshold
        ((daiLiGridCellCenter w (gridOrigin w t) cell).1 - w / 2)
        ((daiLiGridCellCenter w (gridOrigin w t) cell).1 + w / 2) d (atoms cell))
    (cell : ℤ × ℤ) (slot : ℕ)
    (hCandidate : Sum.inr (cell, slot) ∈ daiLiKGeDRegionCandidates P embedding threshold d
      w (gridOrigin w t) rectangles)
    (baseHorizontalRadius baseVerticalRadius : ℝ) (steps : ℕ)
    (hThreshold : 1 ≤ threshold) (hWidth : 1 ≤ w) (hEll : 1 ≤ ell)
    (hBaseHorizontal : baseHorizontalRadius ≤ w / 2)
    (hBaseVertical : baseVerticalRadius ≤ 5 * ell / 2)
    (hBaseHorizontalDiameter : 1 ≤ 2 * baseHorizontalRadius)
    (hBaseVerticalDiameter : 1 ≤ 2 * baseVerticalRadius)
    (hReachHorizontal : w / 2 ≤ baseHorizontalRadius + steps * threshold)
    (hReachVertical : w / 2 ≤ baseVerticalRadius + steps * threshold)
    (hBaseCard : (centeredRectangleQubits embedding
      (daiLiRectangleCenter
        (daiLiKGeDRegionRectangle embedding w (gridOrigin w t) rectangles
          (Sum.inr (cell, slot))).1
        (daiLiKGeDRegionRectangle embedding w (gridOrigin w t) rectangles
          (Sum.inr (cell, slot))).2)
      baseHorizontalRadius baseVerticalRadius).card < d)
    (hBoundaryBudget :
      48 * (w / 2 + w / 2 + threshold) * threshold + (d : ℝ) / 10 < d)
    (hShortPackingScale : 60 * w * ell < d) :
    ∃ recovery : QuantumChannel
        (daiLiKGeDRegionCoreSubsystem P embedding threshold w ell t
          (daiLiBadGridCells P embedding threshold d w (gridOrigin w t)) rectangles
          (Sum.inr (cell, slot))).complementSystem
        (Qubit.QubitRegister ι),
      Correctable (Qubit.QubitRegister ι)
        (daiLiKGeDRegionCoreSubsystem P embedding threshold w ell t
          (daiLiBadGridCells P embedding threshold d w (gridOrigin w t)) rectangles
          (Sum.inr (cell, slot))).complementSystem
        P.semanticCode
        (daiLiKGeDRegionCoreSubsystem P embedding threshold w ell t
          (daiLiBadGridCells P embedding threshold d w (gridOrigin w t)) rectangles
          (Sum.inr (cell, slot))).erasureChannelFromRegister recovery := by
  rcases (mem_daiLiKGeDRegionCandidates_bad_iff P embedding threshold d w
    (gridOrigin w t) rectangles cell slot).1 hCandidate with ⟨hBad, hSlot⟩
  let rectangle := daiLiKGeDRegionRectangle embedding w (gridOrigin w t) rectangles
    (Sum.inr (cell, slot))
  have hRectangle : rectangle ∈ rectangles cell := by
    dsimp [rectangle]
    exact daiLiKGeDRegionRectangle_bad_mem embedding w (gridOrigin w t)
      rectangles cell slot hSlot
  have hRectanglePhysical := hRectangle
  rw [hRectangles cell hBad] at hRectanglePhysical
  have hProperties := daiLiPhysicalGreedyRectangles_piece_properties
    P embedding threshold
      ((daiLiGridCellCenter w (gridOrigin w t) cell).1 - w / 2)
      ((daiLiGridCellCenter w (gridOrigin w t) cell).1 + w / 2) ell
      (by linarith : 0 < ell) (hAtoms cell hBad) d rectangle hRectanglePhysical
  have hSpan := daiLiBadGridRectangle_horizontalSpan P embedding threshold d w
    (gridOrigin w t) atoms rectangles hRectangles cell hBad rectangle hRectangle
  have hVerticalSpan := daiLiBadGridRectangle_verticalSpan_le P embedding threshold d w ell
    (gridOrigin w t) atoms rectangles hAtoms hRectangles (by linarith : 0 < ell)
    cell hBad rectangle hRectangle
  have hHorizontalRadius : daiLiRectangleHorizontalRadius rectangle.1 rectangle.2 = w / 2 := by
    unfold daiLiRectangleHorizontalRadius
    linarith
  have hVerticalRadius : daiLiRectangleVerticalRadius rectangle.1 rectangle.2 ≤ w / 2 := by
    unfold daiLiRectangleVerticalRadius
    linarith
  have hBaseHorizontal' : baseHorizontalRadius ≤
      daiLiRectangleHorizontalRadius rectangle.1 rectangle.2 := by
    rw [hHorizontalRadius]
    exact hBaseHorizontal
  have hBaseVertical' : baseVerticalRadius ≤
      daiLiRectangleVerticalRadius rectangle.1 rectangle.2 := by
    unfold daiLiRectangleVerticalRadius
    linarith [hProperties.1]
  have hReachHorizontal' : daiLiRectangleHorizontalRadius rectangle.1 rectangle.2 ≤
      baseHorizontalRadius + steps * threshold := by
    rw [hHorizontalRadius]
    exact hReachHorizontal
  have hReachVertical' : daiLiRectangleVerticalRadius rectangle.1 rectangle.2 ≤
      baseVerticalRadius + steps * threshold :=
    hVerticalRadius.trans hReachVertical
  have hBoundaryBudget' :
      48 * (daiLiRectangleHorizontalRadius rectangle.1 rectangle.2 +
        daiLiRectangleVerticalRadius rectangle.1 rectangle.2 + threshold) * threshold +
        (d : ℝ) / 10 < d := by
    have hSum : daiLiRectangleHorizontalRadius rectangle.1 rectangle.2 +
        daiLiRectangleVerticalRadius rectangle.1 rectangle.2 + threshold ≤
        w / 2 + w / 2 + threshold := by
      rw [hHorizontalRadius]
      linarith
    have hScale : 0 ≤ 48 * threshold := by nlinarith
    have hScaled := mul_le_mul_of_nonneg_left hSum hScale
    nlinarith
  apply exists_erasureRecovery_of_finiteSubsystem_subset
    (daiLiKGeDRegionCoreSubsystem P embedding threshold w ell t
      (daiLiBadGridCells P embedding threshold d w (gridOrigin w t)) rectangles
      (Sum.inr (cell, slot)))
    (daiLiRectangleSubsystem embedding rectangle.1 rectangle.2)
  · change daiLiKGeDRegionCoreQubits P embedding threshold w ell t
      (daiLiBadGridCells P embedding threshold d w (gridOrigin w t)) rectangles
      (Sum.inr (cell, slot)) ⊆ (daiLiRectangleSubsystem embedding rectangle.1 rectangle.2).selected
    simpa [daiLiRectangleSubsystem, rectangle] using
      (daiLiKGeDRegionCore_subset_rectangle P embedding threshold w ell t
        (daiLiBadGridCells P embedding threshold d w (gridOrigin w t)) rectangles
        (Sum.inr (cell, slot)))
  · simpa [rectangle] using
      (exists_erasureRecovery_daiLiRectangle_of_piece_alternative
        P embedding d hDistance threshold ell w rectangle.1 rectangle.2
        baseHorizontalRadius baseVerticalRadius steps hThreshold hBaseHorizontal'
        hBaseVertical' hBaseHorizontalDiameter hBaseVerticalDiameter hReachHorizontal'
        hReachVertical' hBaseCard hBoundaryBudget' hSpan hWidth hEll hProperties.1
        hShortPackingScale hProperties.2)
end QEC.Locality
