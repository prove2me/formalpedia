-- Prove2me | solution 1 for QEC.Coding.PeriodicCubical4.transpose_boundary2_primalHorizontalLinkFiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T04:49:54.271584+00:00
-- url     : https://prove2.me/submissions/d8ddf488-0240-4d85-8d9a-de8709fdf4a3

import Definitions.hex_21.hex_7d.Def_QEC_Coding_FourDimensionalToricCode_MembraneSyndrome
import Definitions.hex_25.hex_08.Def_QEC_Coding_Stabilizer_PathEnergy
import Definitions.hex_68.hex_83.Def_QEC_Coding_FourDimensionalToricCode_EnergyBarrierLowerBound
import Theorems.hex_cb.hex_ce.Thm_QEC_Coding_PeriodicCubical4_BinarySquare_mem_fullRows
import Theorems.hex_08.hex_15.Thm_QEC_Coding_PeriodicCubical4_BinarySquare_mem_emptyRows
import Theorems.hex_9d.hex_8f.Thm_QEC_Coding_PeriodicCubical4_primalSquareProjection_cellWord_apply
import Theorems.hex_ca.hex_6b.Thm_QEC_Coding_PeriodicCubical4_dualSquareProjection_cellWord_apply
import Theorems.hex_b2.hex_57.Thm_QEC_Coding_PeriodicCubical4_primalHorizontalLinkFiber_apply_coord4
import Theorems.hex_a1.hex_9c.Thm_QEC_Coding_PeriodicCubical4_primalVerticalLinkFiber_apply_coord4
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_54.hex_a4.Thm_QEC_Coding_PauliErrorPath_accumulate_nil
import Theorems.hex_35.hex_69.Thm_QEC_Coding_PauliErrorPath_accumulate_singleton
import Theorems.hex_86.hex_3a.Thm_QEC_Coding_PauliErrorPath_append_increments
import Theorems.hex_e6.hex_b5.Thm_QEC_Coding_PauliErrorPath_endpoint_empty
import Theorems.hex_a5.hex_61.Thm_QEC_Coding_PauliErrorPath_endpoint_reverse
import Theorems.hex_7e.hex_e9.Thm_QEC_Coding_PauliErrorPath_endpoint_singleton
import Theorems.hex_8c.hex_20.Thm_QEC_Coding_PauliErrorPath_endpoint_take
import Theorems.hex_c4.hex_4b.Thm_QEC_Coding_PauliErrorPath_reverse_increments
import Theorems.hex_13.hex_39.Thm_QEC_Coding_PauliErrorPath_stateAt_length
import Theorems.hex_14.hex_dd.Thm_QEC_Coding_PauliErrorPath_stateAt_zero
import Theorems.hex_78.hex_b4.Thm_QEC_Coding_PauliErrorPath_states_getLast_eq_some
import Theorems.hex_dd.hex_f3.Thm_QEC_Coding_PauliErrorPath_states_head_eq_some
import Theorems.hex_0f.hex_eb.Thm_QEC_Coding_PauliErrorPath_states_length
import Theorems.hex_c4.hex_7f.Thm_QEC_Coding_PauliErrorPath_take_increments
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_9e.hex_20.Thm_QEC_Coding_PeriodicCubical4_toricHamiltonian_code
import Theorems.hex_c8.hex_d4.Thm_QEC_Coding_PeriodicCubical4_toricHamiltonian_generators
import Theorems.hex_56.hex_42.Thm_QEC_Coding_PeriodicCubical4_toricHamiltonian_term
import Theorems.hex_c0.hex_85.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_interactionLength_sym2_mk
import Theorems.hex_45.hex_cc.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_63.hex_5a.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_diag_not_mem_fixedGeneratorInteractions
import Theorems.hex_9e.hex_ab.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
import Theorems.hex_1f.hex_70.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_a7.hex_21.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_btExcessEnergy_binaryDagger
import Theorems.hex_a3.hex_dd.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_btExcessEnergy_binaryOne
import Theorems.hex_4a.hex_89.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generatorOperator_adjoint_eq_self
import Theorems.hex_1e.hex_6a.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generatorSupport_eq_support
import Theorems.hex_d9.hex_af.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_mem_syndromeSupport
import Theorems.hex_6b.hex_f8.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_mem_violatedGenerators
import Theorems.hex_d7.hex_3f.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_pathHeight_empty
import Theorems.hex_cf.hex_ec.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_syndromeSupport_binaryOne
import Theorems.hex_b3.hex_84.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_syndromeWeight_binaryOne
import Theorems.hex_fd.hex_82.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_term_adjoint_eq_self
import Theorems.hex_28.hex_57.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_unitDefectEnergy_binaryOne
import Theorems.hex_3c.hex_2b.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_violatedGenerators_binaryDagger
import Theorems.hex_6f.hex_76.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_violatedGenerators_binaryOne
import Theorems.hex_c4.hex_f5.Thm_QEC_Locality_MarkedSeparatorSpine_exposedSide_stop
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm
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
attribute [local simp] QEC.Coding.PauliErrorPath.accumulate_nil
attribute [local simp] QEC.Coding.PauliErrorPath.accumulate_singleton
attribute [local simp] QEC.Coding.PauliErrorPath.append_increments
attribute [local simp] QEC.Coding.PauliErrorPath.endpoint_empty
attribute [local simp] QEC.Coding.PauliErrorPath.endpoint_reverse
attribute [local simp] QEC.Coding.PauliErrorPath.endpoint_singleton
attribute [local simp] QEC.Coding.PauliErrorPath.endpoint_take
attribute [local simp] QEC.Coding.PauliErrorPath.reverse_increments
attribute [local simp] QEC.Coding.PauliErrorPath.stateAt_length
attribute [local simp] QEC.Coding.PauliErrorPath.stateAt_zero
attribute [local simp] QEC.Coding.PauliErrorPath.states_getLast_eq_some
attribute [local simp] QEC.Coding.PauliErrorPath.states_head_eq_some
attribute [local simp] QEC.Coding.PauliErrorPath.states_length
attribute [local simp] QEC.Coding.PauliErrorPath.take_increments
attribute [local simp] QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
attribute [local simp] QEC.Coding.PeriodicCubical4.toricHamiltonian_code
attribute [local simp] QEC.Coding.PeriodicCubical4.toricHamiltonian_generators
attribute [local simp] QEC.Coding.PeriodicCubical4.toricHamiltonian_term
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.interactionLength_sym2_mk
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_diag_not_mem_fixedGeneratorInteractions
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.btExcessEnergy_binaryDagger
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.btExcessEnergy_binaryOne
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.generatorOperator_adjoint_eq_self
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.generatorSupport_eq_support
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.mem_syndromeSupport
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.mem_violatedGenerators
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.pathHeight_empty
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.syndromeSupport_binaryOne
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.syndromeWeight_binaryOne
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.term_adjoint_eq_self
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.unitDefectEnergy_binaryOne
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.violatedGenerators_binaryDagger
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.violatedGenerators_binaryOne
attribute [local simp] QEC.Locality.MarkedSeparatorSpine.exposedSide_stop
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


attribute [local simp] QEC.Coding.PeriodicCubical4.BinarySquare.mem_fullRows
attribute [local simp] QEC.Coding.PeriodicCubical4.BinarySquare.mem_emptyRows
attribute [local simp] QEC.Coding.PeriodicCubical4.primalSquareProjection_cellWord_apply
attribute [local simp] QEC.Coding.PeriodicCubical4.dualSquareProjection_cellWord_apply
attribute [local simp] QEC.Coding.PeriodicCubical4.primalHorizontalLinkFiber_apply_coord4
attribute [local simp] QEC.Coding.PeriodicCubical4.primalVerticalLinkFiber_apply_coord4
section
noncomputable section
namespace QEC.Coding.PeriodicCubical4
open scoped Classical BigOperators
open PauliSymplectic
namespace BinarySquare
end BinarySquare
variable {L : Nat} [NeZero L] [Fact (1 < L)]
private theorem wordPairing_add_right_local {Index : Type*} [Fintype Index]
    (a b c : Word (ZMod 2) Index) :
    wordPairing a (b + c) = wordPairing a b + wordPairing a c := by
  simp [wordPairing_apply, dotProduct, mul_add, Finset.sum_add_distrib]
@[simp] private theorem wordPairing_cellWord_right_local
    {Index : Type*} [Fintype Index] [DecidableEq Index]
    (m : Word (ZMod 2) Index) (i : Index) :
    wordPairing m (cellWord i) = m i := by
  simp only [wordPairing_apply, dotProduct, cellWord]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hji
    simp [hji]
@[simp] private theorem wordPairing_cellWord_left_local
    {Index : Type*} [Fintype Index] [DecidableEq Index]
    (m : Word (ZMod 2) Index) (i : Index) :
    wordPairing (cellWord i) m = m i := by
  rw [wordPairing_apply, dotProduct_comm, ← wordPairing_apply]
  exact wordPairing_cellWord_right_local m i
private theorem coord4_components (c : Coord L) :
    coord4 (c .x) (c .y) (c .z) (c .w) = c := by
  ext a
  cases a <;> rfl
private theorem shift_coord4_x_local (x y z w : ZMod L) :
    shift (coord4 x y z w) .x = coord4 (x + 1) y z w := by
  ext a
  cases a <;> simp [shift, coord4]
private theorem shift_coord4_y_local (x y z w : ZMod L) :
    shift (coord4 x y z w) .y = coord4 x (y + 1) z w := by
  ext a
  cases a <;> simp [shift, coord4]
private theorem shift_coord4_z_local (x y z w : ZMod L) :
    shift (coord4 x y z w) .z = coord4 x y (z + 1) w := by
  ext a
  cases a <;> simp [shift, coord4]
private theorem shift_coord4_w_local (x y z w : ZMod L) :
    shift (coord4 x y z w) .w = coord4 x y z (w + 1) := by
  ext a
  cases a <;> simp [shift, coord4]
private theorem add_one_eq_iff_eq_sub_one (a b : ZMod L) :
    a + 1 = b ↔ a = b - 1 :=
  eq_sub_iff_add_eq.symm
end QEC.Coding.PeriodicCubical4
end
end

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.PeriodicCubical4
open scoped Classical BigOperators
open PauliSymplectic
variable {L : Nat} [NeZero L] [Fact (1 < L)]
namespace QEC.Coding.PeriodicCubical4
theorem _root_.solution (x y : ZMod L) :
    wordLinearMapTranspose boundary2 (primalHorizontalLinkFiber x y) =
      dualXYMembrane x y + dualXYMembrane (x - 1) y := by
  ext p
  rcases p with ⟨c, q⟩
  rw [← coord4_components c]
  calc
    wordLinearMapTranspose boundary2 (primalHorizontalLinkFiber x y)
          (coord4 (c .x) (c .y) (c .z) (c .w), q) =
        wordPairing
          (wordLinearMapTranspose boundary2 (primalHorizontalLinkFiber x y))
          (cellWord (coord4 (c .x) (c .y) (c .z) (c .w), q)) := by
            symm
            apply wordPairing_cellWord_right_local
    _ = wordPairing (primalHorizontalLinkFiber x y)
          (boundary2 (cellWord (coord4 (c .x) (c .y) (c .z) (c .w), q))) :=
      wordPairing_wordLinearMapTranspose _ _ _
    _ = wordPairing (primalHorizontalLinkFiber x y)
          (plaquetteBoundary (coord4 (c .x) (c .y) (c .z) (c .w), q)) := by
      rw [boundary2, linearize_cellWord]
    _ = (dualXYMembrane x y + dualXYMembrane (x - 1) y)
          (coord4 (c .x) (c .y) (c .z) (c .w), q) := by
      cases q <;>
        simp only [plaquetteBoundary, wordPairing_add_right_local,
          wordPairing_cellWord_right_local] <;>
        simp [shift_coord4_x_local, shift_coord4_y_local,
          shift_coord4_z_local, shift_coord4_w_local,
          add_one_eq_iff_eq_sub_one] <;>
        try exact ZModModule.add_self _
end QEC.Coding.PeriodicCubical4
