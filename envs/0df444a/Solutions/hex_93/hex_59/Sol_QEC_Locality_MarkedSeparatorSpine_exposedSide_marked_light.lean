-- Prove2me | solution 1 for QEC.Locality.MarkedSeparatorSpine.exposedSide_marked_light
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T13:44:27.98309+00:00
-- url     : https://prove2.me/submissions/861d8e84-f674-42cb-9258-86105b35a01f

import Definitions.hex_ab.hex_05.Def_QEC_Locality_ConnectivityTradeoff_RecursiveSeparator
import Definitions.hex_94.hex_00.Def_QEC_Locality_SeparatorProfile_Quantitative
import Definitions.hex_8f.hex_d3.Def_QEC_Locality_SeparatorProfile_Weighted
import Theorems.hex_c4.hex_f5.Thm_QEC_Locality_MarkedSeparatorSpine_exposedSide_stop
import Theorems.hex_de.hex_97.Thm_QEC_Locality_MarkedSeparatorSpine_terminalCarrier_subset
import Theorems.hex_dd.hex_e3.Thm_QEC_Locality_MarkedSeparatorSpine_exposedSide_subset
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_23.hex_3d.Thm_QEC_Locality_NoEdgeBetween_mono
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


attribute [local simp] QEC.Locality.MarkedSeparatorSpine.exposedSide_stop
section
namespace QEC.Locality
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
private theorem MarkedSeparatorSpine.exposedSide_disjoint_terminalCarrier
    {G : ConnectivityGraph ι} {marked vertices : Finset ι}
    (spine : MarkedSeparatorSpine G marked vertices) :
    Disjoint spine.exposedSide spine.terminalCarrier := by
  induction spine with
  | stop hpartition hminimum hleftLight hrightLight =>
      simpa [exposedSide, terminalCarrier] using
        (Finset.disjoint_empty_left vertices)
  | @followLeft vertices left separator right hpartition hminimum hleftHeavy subtree ih =>
      apply Finset.disjoint_left.mpr
      intro x hxexposed hxterminal
      rcases Finset.mem_union.mp hxexposed with hxright | hxsub
      · have hxleft := subtree.terminalCarrier_subset hxterminal
        exact (Finset.disjoint_left.mp hpartition.2.2.1) hxleft hxright
      · exact (Finset.disjoint_left.mp ih) hxsub hxterminal
  | @followRight vertices left separator right hpartition hminimum hrightHeavy subtree ih =>
      apply Finset.disjoint_left.mpr
      intro x hxexposed hxterminal
      rcases Finset.mem_union.mp hxexposed with hxleft | hxsub
      · have hxright := subtree.terminalCarrier_subset hxterminal
        exact (Finset.disjoint_left.mp hpartition.2.2.1) hxleft hxright
      · exact (Finset.disjoint_left.mp ih) hxsub hxterminal
private theorem MarkedSeparatorSpine.terminalCarrier_eq_or_marked_heavy
    {G : ConnectivityGraph ι} {marked vertices : Finset ι}
    (spine : MarkedSeparatorSpine G marked vertices) :
    spine.terminalCarrier = vertices ∨
      2 * marked.card < 3 * (marked ∩ spine.terminalCarrier).card := by
  induction spine with
  | stop hpartition hminimum hleftLight hrightLight =>
      exact Or.inl rfl
  | followLeft hpartition hminimum hleftHeavy subtree ih =>
      rcases ih with hterminal | hterminal
      · exact Or.inr (by simpa [terminalCarrier, hterminal] using hleftHeavy)
      · exact Or.inr (by simpa [terminalCarrier] using hterminal)
  | followRight hpartition hminimum hrightHeavy subtree ih =>
      rcases ih with hterminal | hterminal
      · exact Or.inr (by simpa [terminalCarrier, hterminal] using hrightHeavy)
      · exact Or.inr (by simpa [terminalCarrier] using hterminal)
end QEC.Locality
end

set_option autoImplicit false
open QEC QEC.Locality
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace QEC.Locality
namespace MarkedSeparatorSpine
theorem _root_.solution
    {G : ConnectivityGraph ι} {marked vertices : Finset ι}
    (spine : MarkedSeparatorSpine G marked vertices) :
    3 * (marked ∩ spine.exposedSide).card ≤ 2 * marked.card := by
  rcases spine.terminalCarrier_eq_or_marked_heavy with hterminal | hheavy
  · have hempty : spine.exposedSide = ∅ := by
      by_contra hne
      have hnonempty : spine.exposedSide.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      rcases hnonempty with ⟨x, hx⟩
      exact (Finset.disjoint_left.mp spine.exposedSide_disjoint_terminalCarrier)
        hx (by rw [hterminal]; exact spine.exposedSide_subset hx)
    simp [hempty]
  · have hdisjoint : Disjoint (marked ∩ spine.exposedSide)
        (marked ∩ spine.terminalCarrier) := by
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        spine.exposedSide_disjoint_terminalCarrier
    have hunion : (marked ∩ spine.exposedSide).card +
        (marked ∩ spine.terminalCarrier).card ≤ marked.card := by
      rw [← Finset.card_union_of_disjoint hdisjoint]
      exact Finset.card_le_card (Finset.union_subset
        Finset.inter_subset_left Finset.inter_subset_left)
    omega
end MarkedSeparatorSpine
end QEC.Locality
