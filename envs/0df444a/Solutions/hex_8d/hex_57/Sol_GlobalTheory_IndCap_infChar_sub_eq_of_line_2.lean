-- Prove2me | solution 2 for GlobalTheory.IndCap.infChar_sub_eq_of_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:51:15.479079+00:00
-- url     : https://prove2.me/submissions/49dc65db-9fd6-497b-a75b-fc9775ded404

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightFunctionalCharacterStatement
import Definitions.hex_d8.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CapelliOfGelfandStatement
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectorsStatement
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_82.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedModuleNontrivialStatement
import Definitions.hex_36.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CommonKernelCommutingNilpotentStatement
import Definitions.hex_7b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalInvariantSubspaceStatement
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairChangeOfBasisStatement
import Definitions.hex_1f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairInFirstFlagSpaceStatement
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorusStatement
import Definitions.hex_cc.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStableSubspaceExponentFunctionalStatement
import Definitions.hex_2a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitesimalCharacterDifference
import Theorems.hex_15.hex_5c.Thm_P2M_GlobalTheory_IndCap_etr_succ_eq_gelfA__57709ea657d5
import Theorems.hex_90.hex_7e.Thm_P2M_GlobalTheory_IndCap_commute_etr__2337e3312ff5
import Theorems.hex_33.hex_d9.Thm_P2M_GlobalTheory_IndCap_lift_etr__b007b2f93b0b
import Theorems.hex_40.hex_16.Thm_P2M_GlobalTheory_IndCap_epow_restrict__c8075898cae4
import Theorems.hex_af.hex_ba.Thm_P2M_GlobalTheory_IndCap_glRel_restrict__c1043e752c4a
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_7b.hex_dc.Thm_GlobalTheory_GKModule_isKStableOn_kFinVec
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_84.hex_b3.Thm_GlobalTheory_SmoothForms_commute_gelfA
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_a2.hex_0f.Thm_GlobalTheory_T_common_kernel_commuting_nilpotent
import Theorems.hex_07.hex_95.Thm_GlobalTheory_T_finite_dimensional_invariant_subspace
import Theorems.hex_0a.hex_73.Thm_GlobalTheory_T_gl_relations_on_k_finite_vectors
import Theorems.hex_ff.hex_c4.Thm_GlobalTheory_T_highest_weight_functional_character
import Theorems.hex_e7.hex_c2.Thm_GlobalTheory_T_hyperbolic_pair_change_of_basis
import Theorems.hex_63.hex_e0.Thm_GlobalTheory_T_hyperbolic_pair_in_first_flag_space
import Theorems.hex_6c.hex_a7.Thm_GlobalTheory_T_hyperbolic_pair_split_torus
import Theorems.hex_98.hex_8c.Thm_GlobalTheory_T_induced_module_nontrivial
import Theorems.hex_12.hex_3c.Thm_GlobalTheory_T_k_stable_subspace_exponent_functional
import Theorems.hex_e1.hex_5a.Thm_GlobalTheory_T_qdet_apply_eq_prod_of_gelfVal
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
open GlobalTheory GlobalTheory.IndCap
namespace GlobalTheory.IndCap
theorem _root_.solution : GlobalTheory.Published.LanglandsClassification → ∀ (n : ℕ) (ε : Fin n → Bool) (I : IndModule ε) (h : 0 < I.a), I.j ⟨0, h⟩ = 1 → ∀ χ : Fin n → ℂ, (∀ (k : ℕ) v, IsKFin ε I.ρ v → ∃ N : ℕ, actU ε I.ρ ((etr (Egl n) (k + 1) - algebraMap ℂ _ (gelfVal χ (k + 1))) ^ N) v = 0) → ∃ i j, i ≠ j ∧ χ i - χ j = I.s ⟨0, h⟩ := by
  intro hLC n ε I h hj χ hnil
  obtain ⟨hInd, -⟩ := hLC
  obtain ⟨hadm, -, hgk, -⟩ := hInd n ε I
  obtain ⟨A, hA1, hA2, hA3, hA4, -⟩ := GlobalTheory.T.gl_relations_on_k_finite_vectors n ε I.H I.ρ hadm hgk
  set E0 : Fin n → Fin n → Module.End ℂ (kFinVec ε I.ρ) := fun a b => A (Matrix.single a b 1) with hE0
  have hGl0 : GlRel E0 := by simpa using (hA2 1 isUnit_one).1
  set T : ℕ → Module.End ℂ (kFinVec ε I.ρ) := fun k => etr E0 (k + 1) - algebraMap ℂ _ (gelfVal χ (k + 1)) with hT
  have hcommE : ∀ k a b, Commute (etr E0 (k + 1)) (E0 a b) := fun k a b => by
    rw [etr_succ_eq_gelfA']; exact (GlobalTheory.SmoothForms.commute_gelfA _ n E0 hGl0 k a b).symm
  have hcommTE : ∀ k a b, Commute (T k) (E0 a b) := fun k a b =>
    (hcommE k a b).sub_left (Algebra.commute_algebraMap_left _ _)
  have hTcomm : ∀ k l, Commute (T k) (T l) := fun k l =>
    ((commute_etr' E0 _ (hcommTE k) (l + 1))).sub_right (Algebra.commute_algebraMap_right _ _)
  have hnilT : ∀ k (v : kFinVec ε I.ρ), ∃ N : ℕ, (T k ^ N) v = 0 := fun k v => by
    obtain ⟨N, hN⟩ := hnil k v v.2
    refine ⟨N, ?_⟩
    rw [hA3] at hN
    have e : FreeAlgebra.lift ℂ (fun ab : Fin n × Fin n => A (Matrix.single ab.1 ab.2 1))
        ((etr (Egl n) (k + 1) - algebraMap ℂ _ (gelfVal χ (k + 1))) ^ N) = T k ^ N := by
      rw [map_pow, map_sub, AlgHom.commutes, lift_etr']
    rw [e] at hN
    exact Subtype.ext (by simpa using hN)
  have hTK : ∀ κ ∈ Kset ε, ∀ (k : ℕ) (v w : kFinVec ε I.ρ), (w : I.H) = I.ρ κ v →
      ((T k w : kFinVec ε I.ρ) : I.H) = I.ρ κ (T k v : I.H) := fun κ hκ k v w hw => by
    have := hA4 κ hκ (k + 1) v w hw
    simp only [hT, LinearMap.sub_apply, Submodule.coe_sub, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, Submodule.coe_smul, this, hw, map_sub, map_smul]
  haveI : Nontrivial I.H := GlobalTheory.T.induced_module_nontrivial n ε I
  obtain ⟨S, hSfd, hS0, hST⟩ := GlobalTheory.T.finite_dimensional_invariant_subspace n ε I.H I.ρ hadm T hTK
  obtain ⟨v₀, -, hv₀, hv₀T⟩ := GlobalTheory.T.common_kernel_commuting_nilpotent _ T S hSfd hS0 hST hTcomm (fun k v _ => hnilT k v)
  set Y : Submodule ℂ (kFinVec ε I.ρ) := ⨅ k : ℕ, LinearMap.ker (T k) with hY
  have memY : ∀ w, w ∈ Y ↔ ∀ k, T k w = 0 := fun w => by simp [hY, Submodule.mem_iInf]
  have hYE : ∀ a b, ∀ w ∈ Y, E0 a b w ∈ Y := fun a b w hw => (memY _).2 fun k => by
    rw [← Module.End.mul_apply, (hcommTE k a b).eq, Module.End.mul_apply, (memY w).1 hw k, map_zero]
  have hYA : ∀ Z : Matrix (Fin n) (Fin n) ℂ, ∀ w ∈ Y, A Z w ∈ Y := fun Z w hw => by
    rw [Matrix.matrix_eq_sum_single Z]
    simp only [map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    rw [show Matrix.single a b (Z a b) = Z a b • Matrix.single a b 1 by simp [Matrix.smul_single], map_smul,
      LinearMap.smul_apply]
    exact Y.smul_mem _ (hYE a b w hw)

  have hv₀Y : v₀ ∈ Y := (memY v₀).2 hv₀T
  set Y' : Submodule ℂ I.H := Y.map (kFinVec ε I.ρ).subtype with hY'
  have hY'le : Y' ≤ kFinVec ε I.ρ := Submodule.map_subtype_le _ _
  have hY'0 : Y' ≠ ⊥ := by
    intro e
    have : ((v₀ : kFinVec ε I.ρ) : I.H) ∈ Y' := Submodule.mem_map_of_mem hv₀Y
    rw [e, Submodule.mem_bot] at this
    exact hv₀ (Subtype.ext this)
  have hY'K : IsKStableOn ε I.ρ Y' := by
    rintro g hg _ ⟨w, hw, rfl⟩
    have hm : I.ρ g (w : I.H) ∈ kFinVec ε I.ρ := isKStableOn_kFinVec ε I.ρ g hg _ w.2
    refine ⟨⟨_, hm⟩, (memY _).2 fun k => Subtype.ext ?_, rfl⟩
    rw [hTK g hg k w ⟨_, hm⟩ rfl, (memY w).1 hw k]
    simp

  have hW1 : Module.finrank ℂ (I.W ⟨1, Nat.succ_lt_succ h⟩) = 1 := by
    have := I.flag.2.2.1 ⟨0, h⟩
    have hz : Module.finrank ℂ (I.W (⟨0, h⟩ : Fin I.a).castSucc) = 0 := Submodule.finrank_eq_zero.2 I.flag.1
    rw [hz, hj] at this
    exact this.trans (zero_add 1)
  obtain ⟨e, he1, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 hW1.ge)
  have hiso : star e ⬝ᵥ (Jm ε *ᵥ e) = 0 := by
    have hl : e ∈ I.W (Fin.last I.a) := I.flag.2.1 (Fin.le_last _) he1
    exact I.flag.2.2.2 e hl e hl
  obtain ⟨P, p, q, c, hPu, hpq, hPe, hPe', hG⟩ := GlobalTheory.T.hyperbolic_pair_change_of_basis n ε e he0 hiso
  have hPe1 : P *ᵥ Pi.single p 1 ∈ I.W ⟨1, Nat.succ_lt_succ h⟩ := hPe ▸ he1
  have hPe'' : P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1)) := by rw [hPe]; exact hPe'
  obtain ⟨hOffp, hOffq⟩ := GlobalTheory.T.hyperbolic_pair_in_first_flag_space n ε I.a I.j I.W h I.flag hj P p q c hPu hpq hPe1 hPe'' hG
  obtain ⟨hH₀, hsplit, hTc, hTcc⟩ := GlobalTheory.T.hyperbolic_pair_split_torus n ε I.a I.j I.W h I.flag hj P p q c hPu hpq hPe1 hPe'' hG
  set H₀ := P * diagonal (Pi.single p 1 - Pi.single q 1) * P⁻¹ with hH₀def
  set Tc := P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹ with hTcdef
  obtain ⟨ℓ, γ, ⟨y, hyY, hy⟩, hℓN, hℓH, hℓT⟩ := GlobalTheory.T.k_stable_subspace_exponent_functional hInd n ε I h hj H₀ Tc hH₀ hTc hsplit hTcc Y' hY'le hY'0 hY'K

  set E' : Fin n → Fin n → Module.End ℂ Y := fun a b => (A (P * Matrix.single a b 1 * P⁻¹)).restrict
    (fun w hw => hYA _ w hw) with hE'
  have hGl' : GlRel E' := glRel_restrict' Y _ _ (hA2 P hPu).1
  have hetr' : ∀ (k : ℕ) (v : Y), etr E' (k + 1) v = gelfVal χ (k + 1) • v := fun k v => by
    apply Subtype.ext
    have e1 : ((etr E' (k + 1) v : Y) : kFinVec ε I.ρ) = etr (fun a b => A (P * Matrix.single a b 1 * P⁻¹)) (k + 1) v := by
      simp only [etr, LinearMap.sum_apply, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun a _ => epow_restrict' Y _ _ (k + 1) a a v
    rw [e1, (hA2 P hPu).2]
    have := (memY v).1 v.2 k
    simp only [hT, LinearMap.sub_apply, sub_eq_zero, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply] at this
    rw [this]; rfl
  have hqdet := GlobalTheory.T.qdet_apply_eq_prod_of_gelfVal Y n E' χ hGl' hetr'
  set ℓ' : Y →ₗ[ℂ] ℂ := ℓ ∘ₗ (kFinVec ε I.ρ).subtype ∘ₗ Y.subtype with hℓ'
  have hℓ'0 : ℓ' ≠ 0 := by
    obtain ⟨w, hw, rfl⟩ := hyY
    intro e0
    exact hy (by simpa [hℓ'] using LinearMap.congr_fun e0 ⟨w, hw⟩)

  have hE'v : ∀ a b (v : Y), ℓ' (E' a b v) =
      ℓ ((A (P * Matrix.single a b 1 * P⁻¹) (v : kFinVec ε I.ρ) : kFinVec ε I.ρ) : I.H) := fun a b v => rfl
  have hℓ'v : ∀ v : Y, ℓ' v = ℓ ((v : kFinVec ε I.ρ) : I.H) := fun v => rfl
  have hsplitA : ∀ (X X' : Matrix (Fin n) (Fin n) ℂ) (u v : ℂ) (w : Y), X ∈ lieSet ε → X' ∈ lieSet ε →
      ℓ ((A (u • X + v • X') (w : kFinVec ε I.ρ) : kFinVec ε I.ρ) : I.H) =
        u * ℓ (dRep I.ρ X ((w : kFinVec ε I.ρ) : I.H)) + v * ℓ (dRep I.ρ X' ((w : kFinVec ε I.ρ) : I.H)) := by
    intro X X' u v w hX hX'
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, map_add, map_smul, map_smul, hA1 X hX, hA1 X' hX',
      smul_eq_mul, smul_eq_mul]
  have hoffp : ∀ b, b ≠ p → ∀ v : Y, ℓ' (E' p b v) = 0 := fun b hb v => by
    obtain ⟨X, X', hX, hX', hXN, hX'N, he⟩ := hOffp b hb
    rw [hE'v, he, show X + Complex.I • X' = (1 : ℂ) • X + Complex.I • X' by rw [one_smul], hsplitA X X' _ _ v hX hX',
      hℓN X hX hXN _ (v : kFinVec ε I.ρ).2, hℓN X' hX' hX'N _ (v : kFinVec ε I.ρ).2]
    simp
  have hoffq : ∀ b, b ≠ q → ∀ v : Y, ℓ' (E' b q v) = 0 := fun b hb v => by
    obtain ⟨X, X', hX, hX', hXN, hX'N, he⟩ := hOffq b hb
    rw [hE'v, he, show X + Complex.I • X' = (1 : ℂ) • X + Complex.I • X' by rw [one_smul], hsplitA X X' _ _ v hX hX',
      hℓN X hX hXN _ (v : kFinVec ε I.ρ).2, hℓN X' hX' hX'N _ (v : kFinVec ε I.ρ).2]
    simp
  have hdiag : ∀ (u v : ℂ) (r : Fin n), (∀ i, diagonal (Pi.single r (1 : ℂ)) i i =
      u * (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) i + v * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) i) →
      P * Matrix.single r r 1 * P⁻¹ = u • H₀ + v • Tc := by
    intro u v r hr
    have e : Matrix.single r r (1 : ℂ) = u • diagonal (Pi.single p 1 - Pi.single q 1) +
        v • diagonal (Pi.single p Complex.I + Pi.single q Complex.I) := by
      ext i k
      by_cases hik : i = k
      · subst hik
        have := hr i
        simp only [diagonal_apply_eq] at this
        simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
        rw [← this, Matrix.single_apply, Pi.single_apply]
        by_cases h' : r = i <;> simp [h', eq_comm]
      · have hn : ¬ (r = i ∧ r = k) := fun hh => hik (hh.1 ▸ hh.2)
        simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_ne _ hik, smul_zero, add_zero]
        rw [Matrix.single_apply, if_neg hn]
    rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  have hDp : P * Matrix.single p p 1 * P⁻¹ = (1 / 2 : ℂ) • H₀ + (-(Complex.I / 2)) • Tc := hdiag _ _ p fun i => by
    by_cases hi : i = p
    · subst hi; simp [Pi.single_apply, hpq.symm]; ring_nf; rw [Complex.I_sq]; ring
    · by_cases hi' : i = q
      · subst hi'; simp [Pi.single_apply, hi]; ring_nf; rw [Complex.I_sq]; ring
      · simp [Pi.single_apply, hi, hi']
  have hDq : P * Matrix.single q q 1 * P⁻¹ = (-(1 / 2) : ℂ) • H₀ + (-(Complex.I / 2)) • Tc := hdiag _ _ q fun i => by
    by_cases hi : i = p
    · subst hi; simp [Pi.single_apply, hpq]; ring_nf; rw [Complex.I_sq]; ring
    · by_cases hi' : i = q
      · subst hi'; simp [Pi.single_apply, hi]; ring_nf; rw [Complex.I_sq]; ring
      · simp [Pi.single_apply, hi, hi']
  set α : ℂ := (1 / 2 : ℂ) * (I.s ⟨0, h⟩ + n - 1) + (-(Complex.I / 2)) * γ with hα
  set β : ℂ := (-(1 / 2) : ℂ) * (I.s ⟨0, h⟩ + n - 1) + (-(Complex.I / 2)) * γ with hβ
  have hdp : ∀ v : Y, ℓ' (E' p p v) = α * ℓ' v := fun v => by
    rw [hE'v, hDp, hsplitA _ _ _ _ v hH₀ hTc, hℓH _ (v : kFinVec ε I.ρ).2, hℓT _ (v : kFinVec ε I.ρ).2, hℓ'v, hα]
    ring
  have hdq : ∀ v : Y, ℓ' (E' q q v) = β * ℓ' v := fun v => by
    rw [hE'v, hDq, hsplitA _ _ _ _ v hH₀ hTc, hℓH _ (v : kFinVec ε I.ρ).2, hℓT _ (v : kFinVec ε I.ρ).2, hℓ'v, hβ]
    ring
  obtain ⟨i, k, hik, hi, hk⟩ := GlobalTheory.T.highest_weight_functional_character Y n E' χ hGl' hqdet p q hpq ℓ' α β hℓ'0 hoffp hoffq hdp hdq
  exact ⟨i, k, hik, by rw [hi, hk, hα, hβ]; ring⟩
end GlobalTheory.IndCap
