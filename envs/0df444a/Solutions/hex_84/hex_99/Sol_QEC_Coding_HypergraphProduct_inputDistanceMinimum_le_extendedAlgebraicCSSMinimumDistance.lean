-- Prove2me | solution 1 for QEC.Coding.HypergraphProduct.inputDistanceMinimum_le_extendedAlgebraicCSSMinimumDistance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T14:46:27.758937+00:00
-- url     : https://prove2.me/submissions/a1c8624a-fb81-4e4f-b1c1-3345b87c3720

import Definitions.hex_10.hex_1d.Def_QEC_Coding_HypergraphProduct_Distance_Duality
import Definitions.hex_cb.hex_4e.Def_QEC_Coding_HypergraphProduct_Distance_LowerBound
import Theorems.hex_fe.hex_c6.Thm_QEC_Coding_HypergraphProduct_inputDistanceMinimum_le_first
import Theorems.hex_5b.hex_83.Thm_QEC_Coding_HypergraphProduct_inputDistanceMinimum_le_second
import Theorems.hex_b7.hex_2f.Thm_QEC_Coding_HypergraphProduct_inputDistanceMinimum_le_firstTranspose
import Theorems.hex_21.hex_fa.Thm_QEC_Coding_HypergraphProduct_inputDistanceMinimum_le_secondTranspose
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_5b.hex_97.Thm_QEC_Coding_HypergraphProduct_binaryCSSCode_xCode
import Theorems.hex_37.hex_e1.Thm_QEC_Coding_HypergraphProduct_binaryCSSCode_zCode
import Theorems.hex_db.hex_59.Thm_QEC_Coding_HypergraphProduct_chainComplex_boundary1
import Theorems.hex_6d.hex_91.Thm_QEC_Coding_HypergraphProduct_chainComplex_boundary2
import Theorems.hex_4c.hex_6c.Thm_QEC_Coding_HypergraphProduct_firstCode_transposeData
import Theorems.hex_e7.hex_6f.Thm_QEC_Coding_HypergraphProduct_jointTensorWordMap_tmul_fst_apply
import Theorems.hex_4e.hex_1f.Thm_QEC_Coding_HypergraphProduct_jointTensorWordMap_tmul_snd_apply
import Theorems.hex_c4.hex_67.Thm_QEC_Coding_HypergraphProduct_le_finitePredicateMinimum
import Theorems.hex_b9.hex_da.Thm_QEC_Coding_HypergraphProduct_mem_firstCode_iff
import Theorems.hex_de.hex_06.Thm_QEC_Coding_HypergraphProduct_mem_firstTransposeCode_iff
import Theorems.hex_a4.hex_d7.Thm_QEC_Coding_HypergraphProduct_mem_secondCode_iff
import Theorems.hex_dc.hex_46.Thm_QEC_Coding_HypergraphProduct_mem_secondTransposeCode_iff
import Theorems.hex_e6.hex_9b.Thm_QEC_Coding_HypergraphProduct_middleCocycle_mem_firstCoboundaryCheckCode_of_weight_lt
import Theorems.hex_4f.hex_51.Thm_QEC_Coding_HypergraphProduct_middleCycle_mem_middleBoundaryCode_of_weight_lt
import Theorems.hex_0a.hex_63.Thm_QEC_Coding_HypergraphProduct_secondTransposeCode_transposeData
import Theorems.hex_17.hex_e7.Thm_QEC_Coding_HypergraphProduct_supportExtendedWitness_apply_mem
import Theorems.hex_18.hex_05.Thm_QEC_Coding_HypergraphProduct_swapWord_inl_apply
import Theorems.hex_0f.hex_da.Thm_QEC_Coding_HypergraphProduct_swapWord_inr_apply
import Theorems.hex_a5.hex_4b.Thm_QEC_Coding_HypergraphProduct_swapWord_swapWord
import Theorems.hex_c2.hex_8b.Thm_QEC_Coding_HypergraphProduct_wordTensorEquiv_tmul_apply
import Theorems.hex_9e.hex_83.Thm_QEC_Coding_HypergraphProduct_zeroExtend_apply_mem
import Theorems.hex_8e.hex_16.Thm_QEC_Coding_dualChainComplex_boundary1
import Theorems.hex_f5.hex_f0.Thm_QEC_Coding_dualChainComplex_boundary2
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
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.HypergraphProduct.binaryCSSCode_xCode
attribute [local simp] QEC.Coding.HypergraphProduct.binaryCSSCode_zCode
attribute [local simp] QEC.Coding.HypergraphProduct.chainComplex_boundary1
attribute [local simp] QEC.Coding.HypergraphProduct.chainComplex_boundary2
attribute [local simp] QEC.Coding.HypergraphProduct.firstCode_transposeData
attribute [local simp] QEC.Coding.HypergraphProduct.jointTensorWordMap_tmul_fst_apply
attribute [local simp] QEC.Coding.HypergraphProduct.jointTensorWordMap_tmul_snd_apply
attribute [local simp] QEC.Coding.HypergraphProduct.mem_firstCode_iff
attribute [local simp] QEC.Coding.HypergraphProduct.mem_firstTransposeCode_iff
attribute [local simp] QEC.Coding.HypergraphProduct.mem_secondCode_iff
attribute [local simp] QEC.Coding.HypergraphProduct.mem_secondTransposeCode_iff
attribute [local simp] QEC.Coding.HypergraphProduct.secondTransposeCode_transposeData
attribute [local simp] QEC.Coding.HypergraphProduct.supportExtendedWitness_apply_mem
attribute [local simp] QEC.Coding.HypergraphProduct.swapWord_inl_apply
attribute [local simp] QEC.Coding.HypergraphProduct.swapWord_inr_apply
attribute [local simp] QEC.Coding.HypergraphProduct.swapWord_swapWord
attribute [local simp] QEC.Coding.HypergraphProduct.wordTensorEquiv_tmul_apply
attribute [local simp] QEC.Coding.HypergraphProduct.zeroExtend_apply_mem
attribute [local simp] QEC.Coding.dualChainComplex_boundary1
attribute [local simp] QEC.Coding.dualChainComplex_boundary2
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
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator



set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HypergraphProduct
universe u
namespace QEC.Coding.HypergraphProduct
theorem _root_.solution
    {rowOne colOne rowTwo colTwo : Type u}
    [Fintype rowOne] [DecidableEq rowOne]
    [Fintype colOne] [DecidableEq colOne]
    [Fintype rowTwo] [DecidableEq rowTwo]
    [Fintype colTwo] [DecidableEq colTwo]
    (D : Data (ZMod 2) rowOne colOne rowTwo colTwo) :
    inputDistanceMinimum D ≤
      extendedAlgebraicCSSMinimumDistance
        (binaryCSSCode D).xCode (binaryCSSCode D).zCode := by
  classical
  rw [extendedAlgebraicCSSMinimumDistance]
  apply le_finitePredicateMinimum
  intro x hxLogical
  rcases hxLogical with hxCohomology | hxHomology
  · have hxCocycle : x ∈ (chainComplex D).middleCocycleCode.carrier := by
      simpa only [binaryCSSCode_zCode,
        ChainComplexData.middleBoundaryCode_dual_carrier_eq_middleCocycleCode]
        using hxCohomology.1
    have hxNotCoboundary :
        x ∉ (chainComplex D).firstCoboundaryCheckCode.carrier := by
      simpa only [binaryCSSCode_xCode] using hxCohomology.2
    by_contra hLower
    have hxSmall : (HammingWeight x : WithTop Nat) <
        inputDistanceMinimum D := lt_of_not_ge hLower
    have hxSecond : (HammingWeight x : WithTop Nat) <
        extendedMinimumDistance (secondCode D) :=
      hxSmall.trans_le (inputDistanceMinimum_le_second D)
    have hxFirstTranspose : (HammingWeight x : WithTop Nat) <
        extendedMinimumDistance (firstTransposeCode D) :=
      hxSmall.trans_le (inputDistanceMinimum_le_firstTranspose D)
    exact hxNotCoboundary
      (middleCocycle_mem_firstCoboundaryCheckCode_of_weight_lt
        D x hxCocycle hxSecond hxFirstTranspose)
  · have hxCycle : x ∈ (chainComplex D).middleCycleCode.carrier := by
      simpa only [binaryCSSCode_xCode,
        ChainComplexData.firstCoboundaryCheckCode_dual_carrier_eq_middleCycleCode]
        using hxHomology.1
    have hxNotBoundary : x ∉ (chainComplex D).middleBoundaryCode.carrier := by
      simpa only [binaryCSSCode_zCode] using hxHomology.2
    by_contra hLower
    have hxSmall : (HammingWeight x : WithTop Nat) <
        inputDistanceMinimum D := lt_of_not_ge hLower
    have hxFirst : (HammingWeight x : WithTop Nat) <
        extendedMinimumDistance (firstCode D) :=
      hxSmall.trans_le (inputDistanceMinimum_le_first D)
    have hxSecondTranspose : (HammingWeight x : WithTop Nat) <
        extendedMinimumDistance (secondTransposeCode D) :=
      hxSmall.trans_le (inputDistanceMinimum_le_secondTranspose D)
    exact hxNotBoundary
      (middleCycle_mem_middleBoundaryCode_of_weight_lt
        D x hxCycle hxFirst hxSecondTranspose)
end QEC.Coding.HypergraphProduct
