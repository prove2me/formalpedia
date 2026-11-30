-- Prove2me | solution 1 for QEC.Coding.HypergraphProduct.extendedAlgebraicCSSMinimumDistance_diagonal_fullRank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T05:00:42.0794+00:00
-- url     : https://prove2.me/submissions/4d23b763-f699-46dc-9c00-046bc2b31a29

import Definitions.hex_c6.hex_01.Def_QEC_Coding_HypergraphProduct_Distance_Formula
import Definitions.hex_f3.hex_32.Def_QEC_Coding_HypergraphProduct_Locality
import Definitions.hex_ad.hex_ba.Def_QEC_Coding_HypergraphProduct_Diagonal
import Theorems.hex_d7.hex_f1.Thm_QEC_Coding_HypergraphProduct_diagonalTransposeCode_carrier_eq_bot
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_5b.hex_97.Thm_QEC_Coding_HypergraphProduct_binaryCSSCode_xCode
import Theorems.hex_37.hex_e1.Thm_QEC_Coding_HypergraphProduct_binaryCSSCode_zCode
import Theorems.hex_db.hex_59.Thm_QEC_Coding_HypergraphProduct_chainComplex_boundary1
import Theorems.hex_6d.hex_91.Thm_QEC_Coding_HypergraphProduct_chainComplex_boundary2
import Theorems.hex_44.hex_c6.Thm_QEC_Coding_HypergraphProduct_extendedAlgebraicCSSMinimumDistance_le_first_of_second_ne_top
import Theorems.hex_98.hex_af.Thm_QEC_Coding_HypergraphProduct_extendedMinimumDistance_eq_top_iff
import Theorems.hex_4c.hex_6c.Thm_QEC_Coding_HypergraphProduct_firstCode_transposeData
import Theorems.hex_84.hex_99.Thm_QEC_Coding_HypergraphProduct_inputDistanceMinimum_le_extendedAlgebraicCSSMinimumDistance
import Theorems.hex_e7.hex_6f.Thm_QEC_Coding_HypergraphProduct_jointTensorWordMap_tmul_fst_apply
import Theorems.hex_4e.hex_1f.Thm_QEC_Coding_HypergraphProduct_jointTensorWordMap_tmul_snd_apply
import Theorems.hex_b9.hex_da.Thm_QEC_Coding_HypergraphProduct_mem_firstCode_iff
import Theorems.hex_de.hex_06.Thm_QEC_Coding_HypergraphProduct_mem_firstTransposeCode_iff
import Theorems.hex_a4.hex_d7.Thm_QEC_Coding_HypergraphProduct_mem_secondCode_iff
import Theorems.hex_dc.hex_46.Thm_QEC_Coding_HypergraphProduct_mem_secondTransposeCode_iff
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
universe u v
namespace QEC.Coding.HypergraphProduct
theorem _root_.solution
    {Row Col : Type u}
    [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    (H : Matrix Row Col (ZMod 2))
    (hFull : Function.Surjective (Matrix.toLin' H)) :
    extendedAlgebraicCSSMinimumDistance
        (binaryCSSCode (diagonalData H)).xCode
        (binaryCSSCode (diagonalData H)).zCode =
      extendedMinimumDistance (firstCode (diagonalData H)) := by
  have hTransposeCarriers := diagonalTransposeCode_carrier_eq_bot H hFull
  have hFirstTransposeTop :
      extendedMinimumDistance (firstTransposeCode (diagonalData H)) = ⊤ :=
    (extendedMinimumDistance_eq_top_iff _).2 hTransposeCarriers.1
  have hSecondTransposeTop :
      extendedMinimumDistance (secondTransposeCode (diagonalData H)) = ⊤ :=
    (extendedMinimumDistance_eq_top_iff _).2 hTransposeCarriers.2
  have hMinimum : inputDistanceMinimum (diagonalData H) =
      extendedMinimumDistance (firstCode (diagonalData H)) := by
    rw [inputDistanceMinimum, hFirstTransposeTop, hSecondTransposeTop]
    simp [secondCode, firstCode, diagonalData]
  by_cases hFinite :
      extendedMinimumDistance (firstCode (diagonalData H)) = ⊤
  · have hLower :=
      inputDistanceMinimum_le_extendedAlgebraicCSSMinimumDistance
        (diagonalData H)
    rw [hMinimum, hFinite] at hLower
    exact (top_unique hLower).trans hFinite.symm
  · apply le_antisymm
    · exact extendedAlgebraicCSSMinimumDistance_le_first_of_second_ne_top
        (diagonalData H) hFinite
    · rw [← hMinimum]
      exact inputDistanceMinimum_le_extendedAlgebraicCSSMinimumDistance
        (diagonalData H)
end QEC.Coding.HypergraphProduct
