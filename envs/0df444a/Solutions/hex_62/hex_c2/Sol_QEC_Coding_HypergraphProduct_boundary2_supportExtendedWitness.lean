-- Prove2me | solution 1 for QEC.Coding.HypergraphProduct.boundary2_supportExtendedWitness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T11:17:35.469567+00:00
-- url     : https://prove2.me/submissions/4782a00c-12dc-4a34-8383-a52331e1f7bf

import Definitions.hex_b1.hex_dd.Def_QEC_Coding_HypergraphProduct_Distance_Restriction
import Definitions.hex_20.hex_43.Def_QEC_Coding_HypergraphProduct_Distance_Embedding
import Theorems.hex_17.hex_e7.Thm_QEC_Coding_HypergraphProduct_supportExtendedWitness_apply_mem
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_5b.hex_97.Thm_QEC_Coding_HypergraphProduct_binaryCSSCode_xCode
import Theorems.hex_37.hex_e1.Thm_QEC_Coding_HypergraphProduct_binaryCSSCode_zCode
import Theorems.hex_0d.hex_be.Thm_QEC_Coding_HypergraphProduct_boundary2_inl_apply
import Theorems.hex_c6.hex_24.Thm_QEC_Coding_HypergraphProduct_boundary2_inr_apply
import Theorems.hex_db.hex_59.Thm_QEC_Coding_HypergraphProduct_chainComplex_boundary1
import Theorems.hex_6d.hex_91.Thm_QEC_Coding_HypergraphProduct_chainComplex_boundary2
import Theorems.hex_a0.hex_71.Thm_QEC_Coding_HypergraphProduct_inl_eq_zero_of_not_mem_activeFirstColumns
import Theorems.hex_dd.hex_b1.Thm_QEC_Coding_HypergraphProduct_inr_eq_zero_of_not_mem_activeSecondRows
import Theorems.hex_e7.hex_6f.Thm_QEC_Coding_HypergraphProduct_jointTensorWordMap_tmul_fst_apply
import Theorems.hex_4e.hex_1f.Thm_QEC_Coding_HypergraphProduct_jointTensorWordMap_tmul_snd_apply
import Theorems.hex_b9.hex_da.Thm_QEC_Coding_HypergraphProduct_mem_firstCode_iff
import Theorems.hex_de.hex_06.Thm_QEC_Coding_HypergraphProduct_mem_firstTransposeCode_iff
import Theorems.hex_a4.hex_d7.Thm_QEC_Coding_HypergraphProduct_mem_secondCode_iff
import Theorems.hex_dc.hex_46.Thm_QEC_Coding_HypergraphProduct_mem_secondTransposeCode_iff
import Theorems.hex_ee.hex_5b.Thm_QEC_Coding_HypergraphProduct_sum_subtype_eq_sum_of_not_mem_eq_zero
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
attribute [local simp] QEC.Coding.HypergraphProduct.jointTensorWordMap_tmul_fst_apply
attribute [local simp] QEC.Coding.HypergraphProduct.jointTensorWordMap_tmul_snd_apply
attribute [local simp] QEC.Coding.HypergraphProduct.mem_firstCode_iff
attribute [local simp] QEC.Coding.HypergraphProduct.mem_firstTransposeCode_iff
attribute [local simp] QEC.Coding.HypergraphProduct.mem_secondCode_iff
attribute [local simp] QEC.Coding.HypergraphProduct.mem_secondTransposeCode_iff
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


attribute [local simp] QEC.Coding.HypergraphProduct.supportExtendedWitness_apply_mem

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HypergraphProduct
universe u v
namespace QEC.Coding.HypergraphProduct
theorem _root_.solution
    {rowOne colOne rowTwo colTwo : Type u}
    [Fintype rowOne] [DecidableEq rowOne]
    [Fintype colOne] [DecidableEq colOne]
    [Fintype rowTwo] [DecidableEq rowTwo]
    [Fintype colTwo] [DecidableEq colTwo]
    (D : Data (ZMod 2) rowOne colOne rowTwo colTwo)
    (z : Word (ZMod 2) (QubitIndex rowOne colOne rowTwo colTwo))
    (w : Word (ZMod 2)
      (C2Index {c // c ∈ activeFirstColumns z}
        {r // r ∈ activeSecondRows z}))
    (hw : boundary2 (supportRestrictedData D z) w =
      supportRestrictedWord z) :
    boundary2 D (supportExtendedWitness z w) = z := by
  funext q
  cases q with
  | inl p =>
      rcases p with ⟨c₁, c₂⟩
      by_cases hc₁ : c₁ ∈ activeFirstColumns z
      · have hwc := congrFun hw
          (Sum.inl (⟨c₁, hc₁⟩, c₂))
        rw [boundary2_inl_apply] at hwc
        change
          (∑ r₂ : {r // r ∈ activeSecondRows z},
              D.second r₂.1 c₂ * w (⟨c₁, hc₁⟩, r₂)) =
            z (Sum.inl (c₁, c₂)) at hwc
        rw [boundary2_inl_apply]
        calc
          (∑ r₂ : rowTwo,
              D.second r₂ c₂ * supportExtendedWitness z w (c₁, r₂)) =
              ∑ r₂ : {r // r ∈ activeSecondRows z},
                D.second r₂.1 c₂ *
                  supportExtendedWitness z w (c₁, r₂.1) := by
            symm
            refine sum_subtype_eq_sum_of_not_mem_eq_zero
              (activeSecondRows z)
              (fun r₂ => D.second r₂ c₂ *
                supportExtendedWitness z w (c₁, r₂)) ?_
            intro r₂ hr₂
            simp [supportExtendedWitness, hc₁, hr₂]
          _ =
              ∑ r₂ : {r // r ∈ activeSecondRows z},
                D.second r₂.1 c₂ * w (⟨c₁, hc₁⟩, r₂) := by
            apply Finset.sum_congr rfl
            intro r₂ _hr₂
            rw [supportExtendedWitness_apply_mem z w ⟨c₁, hc₁⟩ r₂]
          _ = z (Sum.inl (c₁, c₂)) := hwc
      · rw [boundary2_inl_apply,
          inl_eq_zero_of_not_mem_activeFirstColumns z hc₁ c₂]
        simp [supportExtendedWitness, hc₁]
  | inr p =>
      rcases p with ⟨r₁, r₂⟩
      by_cases hr₂ : r₂ ∈ activeSecondRows z
      · have hwc := congrFun hw
          (Sum.inr (r₁, ⟨r₂, hr₂⟩))
        rw [boundary2_inr_apply] at hwc
        change
          (∑ c₁ : {c // c ∈ activeFirstColumns z},
              D.first r₁ c₁.1 * w (c₁, ⟨r₂, hr₂⟩)) =
            z (Sum.inr (r₁, r₂)) at hwc
        rw [boundary2_inr_apply]
        calc
          (∑ c₁ : colOne,
              D.first r₁ c₁ * supportExtendedWitness z w (c₁, r₂)) =
              ∑ c₁ : {c // c ∈ activeFirstColumns z},
                D.first r₁ c₁.1 *
                  supportExtendedWitness z w (c₁.1, r₂) := by
            symm
            refine sum_subtype_eq_sum_of_not_mem_eq_zero
              (activeFirstColumns z)
              (fun c₁ => D.first r₁ c₁ *
                supportExtendedWitness z w (c₁, r₂)) ?_
            intro c₁ hc₁
            simp [supportExtendedWitness, hc₁]
          _ =
              ∑ c₁ : {c // c ∈ activeFirstColumns z},
                D.first r₁ c₁.1 * w (c₁, ⟨r₂, hr₂⟩) := by
            apply Finset.sum_congr rfl
            intro c₁ _hc₁
            rw [supportExtendedWitness_apply_mem z w c₁ ⟨r₂, hr₂⟩]
          _ = z (Sum.inr (r₁, r₂)) := hwc
      · rw [boundary2_inr_apply,
          inr_eq_zero_of_not_mem_activeSecondRows z r₁ hr₂]
        simp [supportExtendedWitness, hr₂]
end QEC.Coding.HypergraphProduct
