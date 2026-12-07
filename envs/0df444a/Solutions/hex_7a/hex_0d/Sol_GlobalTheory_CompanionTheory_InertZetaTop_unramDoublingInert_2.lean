-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.InertZetaTop.unramDoublingInert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:14:29.768825+00:00
-- url     : https://prove2.me/submissions/fb12aaf7-df76-496b-8e7f-4cc4ea2cd704

import Mathlib
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_2e.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumSpherical
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_fc.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmithNormalFormExistsStatement
import Definitions.hex_41.hex_48.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_FractionExistsOfSmithStatement
import Definitions.hex_de.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CompletionExistsStatement
import Definitions.hex_3c.hex_98.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_AdditiveVectorExistsStatement
import Definitions.hex_0d.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_DualPairingExistsStatement
import Definitions.hex_19.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SpanEqualityStatement
import Definitions.hex_46.hex_89.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_HeisenbergMatrixFactsStatement
import Definitions.hex_2d.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_PointwiseOfSpanHeisenbergStatement
import Definitions.hex_b3.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_LatticeIndexOfSmithStatement
import Definitions.hex_27.hex_80.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_TraceIndexFormulaStatement
import Definitions.hex_9f.hex_da.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmallCornerOfHeisenbergDualStatement
import Definitions.hex_f4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CountOfHeisenbergIndexStatement
import Definitions.hex_81.hex_73.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_LeviDecompositionExistsStatement
import Definitions.hex_26.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CosetSurjectiveOfLeviStatement
import Definitions.hex_92.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CosetInjectiveStatement
import Definitions.hex_b9.hex_80.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SphericalTransitiveOfLeviStatement
import Definitions.hex_86.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmallRankBoundStatement
import Definitions.hex_2b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CosetIntegralStatement
import Definitions.hex_c1.hex_63.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_DoubleCosetSwapStatement
import Definitions.hex_17.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_GeneratingFunctionIdentityStatement
import Definitions.hex_f6.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_RecursionIdentityStatement
import Definitions.hex_86.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_UnramDoublingInert
import Theorems.hex_14.hex_ed.Thm_GlobalTheory_CompanionTheory_InertZetaTop_section_eq
import Theorems.hex_f8.hex_d5.Thm_GlobalTheory_CompanionTheory_InertZetaTop_closedForm_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_66.hex_e7.Thm_Formalism_UG_Final_DosetIndMem
import Theorems.hex_7d.hex_0f.Thm_Formalism_UG_Final_SatakeInert
import Theorems.hex_fd.hex_78.Thm_Formalism_UG_Final_SphericalExistsU
import Theorems.hex_07.hex_fc.Thm_Formalism_UG_P_isCommensurated_integral_unitary_of_unramified
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4b.hex_50.Thm_GlobalTheory_CompanionTheory_InertLevi_edge_last
import Theorems.hex_fd.hex_98.Thm_GlobalTheory_CompanionTheory_InertLevi_edge_mid
import Theorems.hex_a8.hex_61.Thm_GlobalTheory_CompanionTheory_InertLevi_edge_zero
import Theorems.hex_b4.hex_dd.Thm_GlobalTheory_CompanionTheory_InertSpan_blockMatrix_first
import Theorems.hex_f7.hex_c8.Thm_GlobalTheory_CompanionTheory_InertSpan_blockMatrix_last
import Theorems.hex_88.hex_7e.Thm_GlobalTheory_CompanionTheory_InertSpan_blockMatrix_middle
import Theorems.hex_80.hex_9e.Thm_GlobalTheory_CompanionTheory_InertSpan_blockVector_first
import Theorems.hex_29.hex_33.Thm_GlobalTheory_CompanionTheory_InertSpan_blockVector_last
import Theorems.hex_ba.hex_b9.Thm_GlobalTheory_CompanionTheory_InertSpan_blockVector_middle
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_Hk3_Smith_blk_succ_succ
import Theorems.hex_ee.hex_ba.Thm_GlobalTheory_Hk3_Smith_blk_succ_zero
import Theorems.hex_93.hex_db.Thm_GlobalTheory_Hk3_Smith_blk_zero_succ
import Theorems.hex_cb.hex_0c.Thm_GlobalTheory_Hk3_Smith_blk_zero_zero
import Theorems.hex_d5.hex_e2.Thm_GlobalTheory_InertZeta_blk_last
import Theorems.hex_96.hex_6a.Thm_GlobalTheory_InertZeta_blk_mid
import Theorems.hex_58.hex_4d.Thm_GlobalTheory_InertZeta_blk_zero
import Theorems.hex_e3.hex_a0.Thm_GlobalTheory_InertZeta_det_mat_ne_zero
import Theorems.hex_f0.hex_cc.Thm_GlobalTheory_InertZeta_hasSum_small
import Theorems.hex_65.hex_1a.Thm_GlobalTheory_InertZeta_hasSum_spherical
import Theorems.hex_3f.hex_98.Thm_GlobalTheory_InertZeta_len_mat_mul
import Theorems.hex_db.hex_c5.Thm_GlobalTheory_InertZeta_len_of_mem
import Theorems.hex_94.hex_6b.Thm_GlobalTheory_InertZeta_val_mid
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_0f.hex_d6.Thm_GlobalTheory_LFun_IntPtsUnitary_isOpen_isCompact_KU
import Theorems.hex_a0.hex_74.Thm_GlobalTheory_LFun_SatCompare_heckeLin_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_9c.Thm_GlobalTheory_T_additive_vector_exists
import Theorems.hex_8d.hex_a4.Thm_GlobalTheory_T_completion_exists
import Theorems.hex_01.hex_f0.Thm_GlobalTheory_T_coset_injective
import Theorems.hex_c2.hex_0b.Thm_GlobalTheory_T_coset_surjective_of_levi
import Theorems.hex_7a.hex_7a.Thm_GlobalTheory_T_count_of_heisenberg_index
import Theorems.hex_9f.hex_d2.Thm_GlobalTheory_T_double_coset_swap
import Theorems.hex_1b.hex_b4.Thm_GlobalTheory_T_dual_pairing_exists
import Theorems.hex_e9.hex_e5.Thm_GlobalTheory_T_fraction_exists_of_smith
import Theorems.hex_a2.hex_57.Thm_GlobalTheory_T_generating_function_identity
import Theorems.hex_78.hex_dc.Thm_GlobalTheory_T_heisenberg_matrix_facts
import Theorems.hex_8a.hex_49.Thm_GlobalTheory_T_lattice_index_of_smith
import Theorems.hex_dc.hex_b5.Thm_GlobalTheory_T_levi_decomposition_exists
import Theorems.hex_fa.hex_f8.Thm_GlobalTheory_T_pointwise_of_span_heisenberg
import Theorems.hex_bf.hex_20.Thm_GlobalTheory_T_recursion_identity
import Theorems.hex_6b.hex_c7.Thm_GlobalTheory_T_small_corner_of_heisenberg_dual
import Theorems.hex_fc.hex_23.Thm_GlobalTheory_T_small_rank_bound
import Theorems.hex_16.hex_2b.Thm_GlobalTheory_T_smith_normal_form_exists
import Theorems.hex_95.hex_cb.Thm_GlobalTheory_T_span_equality
import Theorems.hex_bd.hex_0c.Thm_GlobalTheory_T_spherical_transitive_of_levi
import Theorems.hex_3f.hex_3b.Thm_GlobalTheory_T_trace_index_formula
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_24.hex_4d.Thm_P2M_GlobalTheory_T_cosetIntegral__99481b71f059
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CompanionTheory.InertLevi.edge_last
attribute [local simp] GlobalTheory.CompanionTheory.InertLevi.edge_mid
attribute [local simp] GlobalTheory.CompanionTheory.InertLevi.edge_zero
attribute [local simp] GlobalTheory.CompanionTheory.InertSpan.blockMatrix_first
attribute [local simp] GlobalTheory.CompanionTheory.InertSpan.blockMatrix_last
attribute [local simp] GlobalTheory.CompanionTheory.InertSpan.blockMatrix_middle
attribute [local simp] GlobalTheory.CompanionTheory.InertSpan.blockVector_first
attribute [local simp] GlobalTheory.CompanionTheory.InertSpan.blockVector_last
attribute [local simp] GlobalTheory.CompanionTheory.InertSpan.blockVector_middle
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Hk3.Smith.blk_succ_succ
attribute [local simp] GlobalTheory.Hk3.Smith.blk_succ_zero
attribute [local simp] GlobalTheory.Hk3.Smith.blk_zero_succ
attribute [local simp] GlobalTheory.Hk3.Smith.blk_zero_zero
attribute [local simp] GlobalTheory.InertZeta.blk_last
attribute [local simp] GlobalTheory.InertZeta.blk_mid
attribute [local simp] GlobalTheory.InertZeta.blk_zero
attribute [local simp] GlobalTheory.InertZeta.val_mid
attribute [local simp] GlobalTheory.LFun.SatCompare.heckeLin_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix MeasureTheory GlobalTheory.SatakeWeyl GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables GlobalTheory GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertZetaTop
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {q n : ℕ}
namespace GlobalTheory.CompanionTheory.InertZetaTop
theorem _root_.solution : UnramDoublingInert := by
  intro L _ _ _ ϖ σ q n hU _ _ μ _ hμ χ hχ s Φ hΦ α w hw
  have hq : q ≠ 0 := by have := hU.2.2.2.2.2.1; omega
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hF : FracExists := GlobalTheory.T.fraction_exists_of_smith GlobalTheory.T.smith_normal_form_exists
  have hsec : (fun g => Φ (io1 σ n g) * w g) = fun g => varX q n (χ ϖ) s ^ len (mat g) * w g := funext fun g => by
    rw [section_eq GlobalTheory.T.completion_exists hU hχ hΦ g (hF L ϖ n hU.2.2.2.1 _ (det_mat_ne_zero g))]
  have hint : ∀ Z, HasSum (fun x : GU σ n ⧸ KU σ n => varX q n (χ ϖ) s ^ len (mat x.out) * w x.out) Z →
      Integrable (fun g => Φ (io1 σ n g) * w g) μ ∧ ∫ g, Φ (io1 σ n g) * w g ∂μ = Z := fun Z hZ => by
    rw [hsec]
    refine GlobalTheory.T.cosetIntegral' _ μ (KU σ n) (GlobalTheory.LFun.IntPtsUnitary.isOpen_isCompact_KU L ϖ σ q n hU).1 hμ _ Z (fun g k hk => ?_) hZ
    have h1 := hw.1 1 ⟨k, hk⟩ g
    have h2 := len_mat_mul (one_mem _) hk g
    simp only [OneMemClass.coe_one, one_mul] at h1 h2
    rw [h1, h2]
  refine ⟨fun hD => ?_, fun hn => hint 1 (hasSum_small GlobalTheory.T.small_rank_bound hU hn (fun g => varX q n (χ ϖ) s ^ len (mat g) * w g)
    fun k hk => ?_)⟩
  · obtain ⟨φ, hφ, h1, -⟩ := Final.SphericalExistsU L ϖ σ q n (n / 2) hU (by omega) (by omega) (fun i => (α i : ℂ))
      fun i => (α i).ne_zero
    have h2 := hasSum_spherical hF (GlobalTheory.T.pointwise_of_span_heisenberg GlobalTheory.T.additive_vector_exists GlobalTheory.T.dual_pairing_exists GlobalTheory.T.span_equality GlobalTheory.T.heisenberg_matrix_facts)
      (GlobalTheory.T.count_of_heisenberg_index GlobalTheory.T.heisenberg_matrix_facts (GlobalTheory.T.lattice_index_of_smith GlobalTheory.T.smith_normal_form_exists) GlobalTheory.T.trace_index_formula) (GlobalTheory.T.small_corner_of_heisenberg_dual GlobalTheory.T.heisenberg_matrix_facts GlobalTheory.T.dual_pairing_exists) GlobalTheory.T.generating_function_identity (GlobalTheory.T.coset_surjective_of_levi GlobalTheory.T.levi_decomposition_exists)
      GlobalTheory.T.coset_injective GlobalTheory.T.levi_decomposition_exists (GlobalTheory.T.spherical_transitive_of_levi GlobalTheory.T.levi_decomposition_exists) GlobalTheory.T.small_rank_bound GlobalTheory.T.recursion_identity hU (n / 2) n (by omega) (by omega)
      (fun i => (α i : ℂ)) (varX q n (χ ϖ) s) (varY q (χ ϖ) s) φ (fun i => (α i).ne_zero) (by
        rw [varX, varY, neg_add, neg_add, Complex.cpow_add _ _ hq0, Complex.cpow_add _ _ hq0, Complex.cpow_neg_one,
          Complex.cpow_neg _ (n : ℂ), Complex.cpow_natCast]
        field_simp) hD.1 hD.2 hφ h1
    have h3 := hint _ (GlobalTheory.T.double_coset_swap _ (KU σ n) (P.isCommensurated_integral_unitary_of_unramified hU n) (fun g => varX q n (χ ϖ) s ^ len (mat g)) w φ _
      (fun a b g => by simp only [len_mat_mul a.2 b.2]) hw.1 (fun g => by
        rw [hw.2.2 _ (Final.DosetIndMem _ _ ℂ g), Final.SatakeInert L ϖ σ q n (n / 2) hU (by omega) (by omega) _
          (fun i => (α i).ne_zero) _ (Final.DosetIndMem _ _ ℂ g) φ hφ, Pi.smul_apply, h1, smul_eq_mul, mul_one]) h2)
    exact ⟨h3.1, h3.2, fun m hm => h3.2.trans (closedForm_eq hq n m _ s α hm)⟩
  · have h1 := hw.1 1 ⟨k, hk⟩ 1
    simp only [OneMemClass.coe_one, one_mul] at h1
    rw [len_of_mem hk, h1, hw.2.1, pow_zero, mul_one]
end GlobalTheory.CompanionTheory.InertZetaTop
