-- Prove2me | solution 1 for QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex.exists_local_reduction_of_selected_heavy_vertex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T05:20:15.762556+00:00
-- url     : https://prove2.me/submissions/fd389801-63e1-4bbd-bad9-adef8b274229

import Definitions.hex_1f.hex_a2.Def_QEC_Coding_QuantumTanner_CayleyLink
import Definitions.hex_1f.hex_93.Def_QEC_Coding_QuantumTanner_NormalViews
import Definitions.hex_03.hex_09.Def_QEC_Coding_QuantumTanner_ViewAssembly
import Definitions.hex_69.hex_73.Def_QEC_Coding_QuantumTanner_LocalReduction
import Definitions.hex_42.hex_bd.Def_QEC_Coding_QuantumTanner_HeavySelection
import Definitions.hex_e0.hex_77.Def_QEC_Coding_QuantumTanner_ExceptionalVertices
import Definitions.hex_65.hex_e0.Def_QEC_Coding_QuantumTanner_NeighborViews
import Theorems.hex_0e.hex_17.Thm_QEC_Coding_QuantumTanner_LeftRightCayleySquareComplex_exists_punctured_approximations_of_normal_neighbors
import Theorems.hex_8e.hex_9a.Thm_QEC_Coding_QuantumTanner_LeftRightCayleySquareComplex_exists_balanced_nonexceptional_neighbor_punctures
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_88.hex_d2.Thm_QEC_Coding_QuantumTanner_Data_blockLength_eq
import Theorems.hex_22.hex_56.Thm_QEC_Coding_QuantumTanner_Family_ofData_blockLength
import Theorems.hex_96.hex_41.Thm_QEC_Coding_QuantumTanner_Family_ofData_encodedDimension
import Theorems.hex_c9.hex_c1.Thm_QEC_Coding_QuantumTanner_LeftRightCayleySquareComplex_cutoff_mul_incoming_heavyDegree_le_twice_localWeight
import Theorems.hex_f7.hex_45.Thm_QEC_Coding_QuantumTanner_LeftRightCayleySquareComplex_localExtension_apply_link
import Theorems.hex_a5.hex_07.Thm_QEC_Coding_QuantumTanner_LeftRightCayleySquareComplex_localRestriction_localExtension
import Theorems.hex_9b.hex_d7.Thm_QEC_Coding_QuantumTanner_exists_punctured_minimumDistance
import Theorems.hex_de.hex_11.Thm_QEC_Coding_QuantumTanner_exists_tensor_weight_reduction_of_punctured_approximation
import Theorems.hex_8e.hex_16.Thm_QEC_Coding_dualChainComplex_boundary1
import Theorems.hex_f5.hex_f0.Thm_QEC_Coding_dualChainComplex_boundary2
import Theorems.hex_81.hex_5a.Thm_QEC_QLDPC_CheckIncidence_mem_checkSupport
import Theorems.hex_70.hex_b2.Thm_QEC_QLDPC_CheckIncidence_mem_variableSupport
import Theorems.hex_18.hex_99.Thm_QEC_QLDPC_FiniteQuditCheckPresentation_blockLength_eq_card
import Theorems.hex_3a.hex_bf.Thm_QEC_QLDPC_FiniteQuditCheckPresentation_incidence_iff_mem_region
import Theorems.hex_2c.hex_3c.Thm_QEC_QLDPC_FiniteQuditCheckPresentation_mem_variableSupport_iff_mem_region
import Theorems.hex_44.hex_f4.Thm_QEC_QLDPC_FiniteQuditCheck_globalOperator_eq_extendLocalToRegister
import Theorems.hex_71.hex_8e.Thm_QEC_QLDPC_QuantumCodeFamily_blockLength_eq_card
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
attribute [local simp] QEC.Coding.QuantumTanner.Data.blockLength_eq
attribute [local simp] QEC.Coding.QuantumTanner.Family.ofData_blockLength
attribute [local simp] QEC.Coding.QuantumTanner.Family.ofData_encodedDimension
attribute [local simp] QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex.localExtension_apply_link
attribute [local simp] QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex.localRestriction_localExtension
attribute [local simp] QEC.Coding.dualChainComplex_boundary1
attribute [local simp] QEC.Coding.dualChainComplex_boundary2
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_checkSupport
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_variableSupport
attribute [local simp] QEC.QLDPC.FiniteQuditCheck.globalOperator_eq_extendLocalToRegister
attribute [local simp] QEC.QLDPC.FiniteQuditCheckPresentation.blockLength_eq_card
attribute [local simp] QEC.QLDPC.FiniteQuditCheckPresentation.incidence_iff_mem_region
attribute [local simp] QEC.QLDPC.FiniteQuditCheckPresentation.mem_variableSupport_iff_mem_region
attribute [local simp] QEC.QLDPC.QuantumCodeFamily.blockLength_eq_card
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



set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.QuantumTanner QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex
open Classical
universe v
variable {G A B Square : Type v} [Group G] [Fintype G] [Fintype A] [Fintype B]
  [Fintype Square]
namespace QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex
theorem _root_.solution
    (X : LeftRightCayleySquareComplex G A B Square) (hX : X.HasCayleyLinkIdentities)
    (CA : LinearCode (ZMod 2) A) (CB : LinearCode (ZMod 2) B)
    (dA dB w p : Nat) (hA : MinimumDistance CA dA) (hB : MinimumDistance CB dB)
    (hCard : Fintype.card A = Fintype.card B) (hp : p ≤ Fintype.card A)
    (hpA : p < dA) (hpB : p < dB)
    (hRobust : IsRobustWithPunctureResistance CA CB w p)
    (hBudget : 2 * w ≤ (dA - p) * (dB - p))
    (side : Bool) (x : Word (ZMod 2) Square) (cutoff : Nat)
    (normal exceptional : Finset G) (g : G) (threshold : ℝ)
    (hHeavy : threshold ≤ (∑ h ∈ normal, X.heavyUnionGraph side x cutoff h g : Nat))
    (hBad : (∑ h ∈ exceptional, X.unionCayleyGraph h g) ≤ p)
    (rowError columnError : Nat)
    (hCovers : ∀ h ∉ exceptional, ∃ rows : Finset A, ∃ columns : Finset B,
      X.localRestriction (h, side) x ∈ (dualTensorCode CA CB).carrier ∧
      SupportCovered (X.localRestriction (h, side) x) rows columns ∧
      rows.card < dA ∧ columns.card < dB ∧
      rows.card ≤ columnError ∧ columns.card ≤ rowError)
    (hErrors : Fintype.card B * columnError + Fintype.card A * rowError ≤ w)
    (hMargin : (3 * (Fintype.card B * columnError + Fintype.card A * rowError) +
      2 * (p * Fintype.card B + Fintype.card A * p) : Nat) <
      (cutoff : ℝ) * threshold) :
    ∃ c : Word (ZMod 2) (A × B), c ∈ (tensorCode CA CB).carrier ∧
      HammingWeight (X.localRestriction (g, !side) x + c) <
        HammingWeight (X.localRestriction (g, !side) x) := by
  obtain ⟨removedA, removedB, hEqual, hSizeA, hLeft, hRight⟩ :=
    X.exists_balanced_nonexceptional_neighbor_punctures g exceptional p hCard hp hBad
  have hSizeB : removedB.card ≤ p := hEqual ▸ hSizeA
  have hLowerA : HasMinimumDistanceAtLeast CA dA := hA.choose_spec.2.2.2
  have hLowerB : HasMinimumDistanceAtLeast CB dB := hB.choose_spec.2.2.2
  obtain ⟨dA', hMinA', hDistanceA⟩ :=
    exists_punctured_minimumDistance CA dA hA removedA (hSizeA.trans_lt hpA)
  obtain ⟨dB', hMinB', hDistanceB⟩ :=
    exists_punctured_minimumDistance CB dB hB removedB (hSizeB.trans_lt hpB)
  have hBudget' : 2 * w ≤ dA' * dB' := by
    have hDA : dA - p ≤ dA' := (by omega : dA - p ≤ dA - removedA.card).trans hDistanceA
    have hDB : dB - p ≤ dB' := (by omega : dB - p ≤ dB - removedB.card).trans hDistanceB
    exact hBudget.trans (Nat.mul_le_mul hDA hDB)
  obtain ⟨C, R, hC, hR, hCError, hRError⟩ :=
    X.exists_punctured_approximations_of_normal_neighbors hX CA CB dA dB hLowerA hLowerB
      x g (!side) removedA removedB rowError columnError
      (fun a => by
        obtain ⟨rows, columns, hLocal, hCover, hRows, hColumns, hRow, hColumn⟩ :=
          hCovers _ (hLeft a)
        exact ⟨rows, columns, by simpa only [Bool.not_not] using hLocal,
          by simpa only [Bool.not_not] using hCover, hRows, hColumns, hColumn⟩)
      (fun b => by
        obtain ⟨rows, columns, hLocal, hCover, hRows, hColumns, hRow, hColumn⟩ :=
          hCovers _ (hRight b)
        exact ⟨rows, columns, by simpa only [Bool.not_not] using hLocal,
          by simpa only [Bool.not_not] using hCover, hRows, hColumns, hRow⟩)
  have hWeight := X.cutoff_mul_incoming_heavyDegree_le_twice_localWeight
    hX side x cutoff normal g
  have hRealWeight : (cutoff : ℝ) * threshold ≤
      (2 * HammingWeight (X.localRestriction (g, !side) x) : Nat) := by
    have hScaled := mul_le_mul_of_nonneg_left hHeavy (Nat.cast_nonneg cutoff)
    have hWeight' : ((cutoff * (∑ h ∈ normal, X.heavyUnionGraph side x cutoff h g) : Nat) : ℝ) ≤
        (2 * HammingWeight (X.localRestriction (g, !side) x) : Nat) := by exact_mod_cast hWeight
    simp only [Nat.cast_mul] at hWeight'
    simpa only [Nat.cast_mul] using hScaled.trans hWeight'
  have hNatMargin : 3 * (Fintype.card B * columnError + Fintype.card A * rowError) +
      2 * (p * Fintype.card B + Fintype.card A * p) <
      2 * HammingWeight (X.localRestriction (g, !side) x) := by
    exact_mod_cast hMargin.trans_le hRealWeight
  have hLoss : removedA.card * Fintype.card B + Fintype.card A * removedB.card ≤
      p * Fintype.card B + Fintype.card A * p :=
    Nat.add_le_add (Nat.mul_le_mul_right _ hSizeA) (Nat.mul_le_mul_left _ hSizeB)
  apply exists_tensor_weight_reduction_of_punctured_approximation CA CB removedA removedB
    dA' dB' w hMinA' hMinB' (hRobust removedA removedB hEqual hSizeA) hBudget'
    (X.localRestriction (g, !side) x) C R hC hR
  · omega
  · omega
end QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex
