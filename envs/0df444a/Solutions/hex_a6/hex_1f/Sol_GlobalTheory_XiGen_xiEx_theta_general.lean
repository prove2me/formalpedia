-- Prove2me | solution 1 for GlobalTheory.XiGen.xiEx_theta_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:25:05.353648+00:00
-- url     : https://prove2.me/submissions/1fc72cc9-42ec-4348-a764-45bfd283b82f

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_d5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaRelationOfIndicatorRelationSplitStatement
import Definitions.hex_43.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HomLatticeVolumeCompletionSplitPlaceStatement
import Definitions.hex_bd.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAddMonoidHomOfLinearRelations
import Definitions.hex_1d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefInTranslate
import Definitions.hex_c7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiExThetaGeneral
import Theorems.hex_fe.hex_06.Thm_GlobalTheory_XiGen_resV_linSub_sum
import Theorems.hex_20.hex_1f.Thm_GlobalTheory_XiGen_resV_linSub_zero
import Theorems.hex_32.hex_cd.Thm_GlobalTheory_XiGen_lamC_of_mem
import Theorems.hex_76.hex_6b.Thm_GlobalTheory_XiGen_lamC_mul
import Theorems.hex_b9.hex_e1.Thm_GlobalTheory_XiGen_lamC_sum
import Theorems.hex_d3.hex_31.Thm_GlobalTheory_XiGen_ratCast_mem
import Theorems.hex_2d.hex_3f.Thm_GlobalTheory_XiGen_lamC_ratCast_mul
import Theorems.hex_45.hex_c6.Thm_GlobalTheory_XiGen_subBG_congr
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_ec.hex_8a.Thm_Formalism_L2_G_Pend_aw_eq_iff
import Theorems.hex_bf.hex_63.Thm_Formalism_L2_G_setting
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_7c.hex_f1.Thm_Formalism_L2_Ker_lamC_mul
import Theorems.hex_ea.hex_f0.Thm_Formalism_L2_Ker_lamC_of_mem
import Theorems.hex_a0.hex_42.Thm_Formalism_L2_Ker_lamC_sum
import Theorems.hex_6f.hex_0c.Thm_Formalism_L2_Ker_taylor_sum
import Theorems.hex_5e.hex_90.Thm_Formalism_L2_Ker_taylor_zero
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_10.hex_1c.Thm_Formalism_MainNotions_J_hs2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3b.hex_fd.Thm_GlobalTheory_AlgTranslate_taylor_sum
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_5d.hex_49.Thm_GlobalTheory_T_homLattice_volume_completion_splitPlace
import Theorems.hex_72.hex_2a.Thm_GlobalTheory_T_kernelTheta_relation_of_indicator_relation_split
import Theorems.hex_85.hex_eb.Thm_GlobalTheory_ThetaConj_taylor_mul
import Theorems.hex_73.hex_fb.Thm_GlobalTheory_ThetaConj_taylor_zero
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_57.hex_41.Thm_GlobalTheory_TwU_KapLawLt_congr
import Theorems.hex_0e.hex_05.Thm_GlobalTheory_TwU_LamPos_even
import Theorems.hex_90.hex_de.Thm_GlobalTheory_TwU_frecG_eq
import Theorems.hex_a9.hex_8c.Thm_GlobalTheory_exists_addMonoidHom_of_linear_relations
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
import Theorems.hex_9d.hex_44.Thm_GlobalTheory_taylor_mul
import Theorems.hex_de.hex_14.Thm_GlobalTheory_taylor_sum
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_f4.hex_10.Thm_PI_KLW_Unimod_zero_mem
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
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.XiGen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.XiGen
theorem _root_.solution : letI := fun D : D7 => D.host.cmStar; ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → δ ≠ 0 → TaylorLogMetric.IsChi D χ → B.LatAll → B.VecP χ → B.EqP χ → GL3Theta.modelXi D → GL3Theta.movesCompose D → ∀ (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ), 0 < cl → (∀ Q ∈ SS, Formalism.L2.Col.conjPrime₂ Q ∉ SS) → ∀ (p : ℕ) [Fact p.Prime] (X : Sys p) (E : CEmb X.G) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (fd : FData X D) (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (Ξ₀ : ∀ j, X.Lt j → X.Lt (j + 1) → Formalism.L2.Col.HomE D.host.E ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) → ℂ) (muT : ℕ → (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)ˣ → ℂ) (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v) (c : ℂ_[p]), PairOK X fd B χ SS cl Ξ₀ muT ρ → ∀ (v : X.Pl) (j : ℕ), j < X.mm → AwayTie X E fd χ lam SS cl Ξ₀ muT ρ v j → letI := wittFractionAlgebraCp p; letI := algKfC E; XiEx X ℂ_[p] (thFOf X pos (FrecG E pos fd B χ lam SS cl Ξ₀ muT c)) v j := by
  intro D cc δ B χ hcurve hdelta hδ hchi hLat hVec hEq hmod hmoves SS cl hcl hSS p _ X E pos fd lam Ξ₀ muT ρ c hOK v j hj hA
  obtain ⟨P, hsplit, hAA, hPS, hPcS, hcP, hcPc, hρ1, hρ2, u, u', hu, hu', H⟩ := hA
  letI := wittFractionAlgebraCp p
  letI := algKfC E
  set K := thFOf X pos (FrecG E pos fd B χ lam SS cl Ξ₀ muT c) with hK
  have hp0 : (p : X.G.Kf) ≠ 0 := by
    intro h
    have := congrArg E.iK h
    rw [map_natCast, map_zero] at this
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) this
  have hu0 : u ≠ 0 := by rintro rfl; exact hu.2 1 one_pos (Submodule.zero_mem _)
  have hu0' : u' ≠ 0 := by rintro rfl; exact hu'.2 1 one_pos (Submodule.zero_mem _)
  let kk : X.Lt j → X.Lt (j + 1) → X.G.Kf := fun La La' => u ^ len X v j La.2 * u' ^ len X v (j + 1) La'.2 *
    (p : X.G.Kf) ^ (-(((X.G.P.n' v / 2 : ℕ) : ℤ) * volE X v j La.2 La'.2))
  have hkk : ∀ La La', kk La La' ≠ 0 := fun La La' =>
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hu0) (zpow_ne_zero _ hu0')) (zpow_ne_zero _ hp0)
  let I : Aw X v j → Type := fun a => {q : X.Lt j × X.Lt (j + 1) //
    (X.Pj j).IsLatTup q.1.2 ∧ (X.Pj (j + 1)).IsLatTup q.2.2 ∧ aw X v j q.1 q.2 = a}
  have hrel : ∀ a (s : Finset (I a)) (cc : I a → ℚ),
      ∑ i ∈ s, cc i • (fun i : I a => X.ind v j i.1.1.2 i.1.2.2) i = 0 →
        ∑ i ∈ s, cc i • (fun i : I a => (kk i.1.1 i.1.2)⁻¹ • K j i.1.1 i.1.2) i = 0 := by
    intro a s cq hY
    rcases s.eq_empty_or_nonempty with hs | ⟨i₀, hi₀⟩
    · subst hs; simp
    set La₀ := i₀.1.1 with hLa₀
    set La₀' := i₀.1.2 with hLa₀'
    have hL0 : (X.Pj j).IsLatTup La₀.2 := i₀.2.1
    have hL0' : (X.Pj (j + 1)).IsLatTup La₀'.2 := i₀.2.2.1
    have hHi := fun i : I a => H i.1.1 La₀ i.1.2 La₀' i.2.1 i.2.2.1 hL0 hL0' (i.2.2.2.trans i₀.2.2.2.symm)
    have hOKi := fun i : I a => hOK j hj i.1.1 i.1.2 i.2.1 i.2.2.1
    obtain ⟨hAdm0, hDat0, -, -, hsc0, -, -, hfr0⟩ := hOK j hj La₀ La₀' hL0 hL0'

    obtain ⟨φ, -, hvol⟩ := GlobalTheory.T.homLattice_volume_completion_splitPlace D p X v j (ρ v) P hAA hρ1 hρ2
    let NN : (X.Pj j).Tup → Submodule (𝓞 D.host.E) (Fin ((X.Pj j).m + 1) → D.host.E) := fun L => fd.kerN j (La₀.1, L)
    let NN' : (X.Pj (j + 1)).Tup → Submodule (𝓞 D.host.E) (Fin ((X.Pj (j + 1)).m + 1) → D.host.E) :=
      fun L => fd.kerN (j + 1) (La₀'.1, L)
    let S : Set ((X.Pj j).Tup × (X.Pj (j + 1)).Tup) := {q | (X.Pj j).IsLatTup q.1 ∧ (X.Pj (j + 1)).IsLatTup q.2 ∧
      aw X v j (La₀.1, q.1) (La₀'.1, q.2) = a}
    have hS : ∀ q ∈ S, (X.Pj j).IsLatTup q.1 ∧ (X.Pj (j + 1)).IsLatTup q.2 ∧ TaylorLogMetric.admitted D _ _ (NN q.1) (NN' q.2) ∧
        Submodule.span (X.G.P.W v) ((fun x k => ρ v (x k)) '' (NN q.1 : Set (Fin ((X.Pj j).m + 1) → D.host.E))) =
          (X.latAt v j q.1).map (((fd.frM j La₀ v).mulVecLin).restrictScalars (X.G.P.W v)) ∧
        Submodule.span (X.G.P.W v) ((fun x k => ρ v (x k)) '' (NN' q.2 : Set (Fin ((X.Pj (j + 1)).m + 1) → D.host.E))) =
          (X.latAt v (j + 1) q.2).map (((fd.frM (j + 1) La₀' v).mulVecLin).restrictScalars (X.G.P.W v)) := by
      rintro q ⟨h1, h2, h3⟩
      obtain ⟨hA1, -, -, -, -, -, -, hf⟩ := hOK j hj (La₀.1, q.1) (La₀'.1, q.2) h1 h2
      obtain ⟨-, -, hm, hm', -⟩ := H (La₀.1, q.1) La₀ (La₀'.1, q.2) La₀' h1 h2 hL0 hL0' (h3.trans i₀.2.2.2.symm)
      obtain ⟨-, -, hs1, hs2⟩ := hf v
      refine ⟨h1, h2, hA1, ?_, ?_⟩
      · rw [← hm]; exact hs1
      · rw [← hm']; exact hs2
    obtain ⟨hdet, hdet', -⟩ := hfr0 v
    have hV := hvol (fd.frM j La₀ v) (fd.frM (j + 1) La₀' v) hdet hdet' NN NN' S hS
    have hcomp : ∀ i : I a, (La₀.1, i.1.1.2) = i.1.1 ∧ (La₀'.1, i.1.2.2) = i.1.2 := fun i => by
      have := (aw_eq_iff X v j _ _ _ _).1 (i.2.2.2.trans i₀.2.2.2.symm)
      exact ⟨Prod.ext this.1.1.symm rfl, Prod.ext this.2.1.symm rfl⟩
    have hqS : ∀ i : I a, (i.1.1.2, i.1.2.2) ∈ S := fun i => by
      refine ⟨i.2.1, i.2.2.1, ?_⟩
      show aw X v j (La₀.1, i.1.1.2) (La₀'.1, i.1.2.2) = a
      rw [(hcomp i).1, (hcomp i).2]
      exact i.2.2.2
    have hNN : ∀ i : I a, NN i.1.1.2 = fd.kerN j i.1.1 := fun i => by
      show fd.kerN j (La₀.1, i.1.1.2) = fd.kerN j i.1.1
      rw [(hcomp i).1]
    have hNN' : ∀ i : I a, NN' i.1.2.2 = fd.kerN (j + 1) i.1.2 := fun i => by
      show fd.kerN (j + 1) (La₀'.1, i.1.2.2) = fd.kerN (j + 1) i.1.2
      rw [(hcomp i).2]

    have hind : (∑ i : ↥s, (cq i.1 : ℂ) • Set.indicator (GL3Theta.YP D P (fd.kerN j i.1.1.1) (fd.kerN (j + 1) i.1.1.2) :
        Set (Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj j).m + 1)) (GL3Theta.EP D P)))
        (1 : Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj j).m + 1)) (GL3Theta.EP D P) → ℂ)) = 0 := by
      funext y
      have hy0 := congrFun hY ((fd.frM (j + 1) La₀' v)⁻¹ * y.map φ * fd.frM j La₀ v)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy0 ⊢
      have hi : ∀ i : I a, Set.indicator (GL3Theta.YP D P (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2) :
          Set (Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj j).m + 1)) (GL3Theta.EP D P))) 1 y =
          ((X.ind v j i.1.1.2 i.1.2.2 ((fd.frM (j + 1) La₀' v)⁻¹ * y.map φ * fd.frM j La₀ v) : ℚ) : ℂ) := by
        intro i
        have hy := (hV _ (hqS i)).1 y
        rw [hNN i, hNN' i] at hy
        by_cases hm : y ∈ GL3Theta.YP D P (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2)
        · rw [Set.indicator_of_mem hm, Pi.one_apply, hy.1 hm]; simp
        · rw [Set.indicator_of_notMem hm]
          have hne := fun h => hm (hy.2 h)
          revert hne
          unfold Sys.ind
          split_ifs <;> simp
      rw [Finset.sum_coe_sort s (fun i => (cq i : ℂ) * Set.indicator (GL3Theta.YP D P (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2) :
          Set (Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj j).m + 1)) (GL3Theta.EP D P))) 1 y)]
      simp only [hi]
      exact_mod_cast hy0
    have hker := GlobalTheory.T.kernelTheta_relation_of_indicator_relation_split D cc δ B χ hcurve hdelta hδ hchi hLat hVec hEq hmod hmoves SS cl hcl hSS
      ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) P hsplit hPS hPcS hcP hcPc (fd.kerN j La₀) (fd.kerN (j + 1) La₀')
      (xiM X fd Ξ₀ j La₀ La₀') hAdm0 hDat0 (↥s) (fun i => fd.kerN j i.1.1.1) (fun i => fd.kerN (j + 1) i.1.1.2)
      (fun i => ⟨(hOKi i.1).1, (hHi i.1).1, (hHi i.1).2.1⟩) (fun i => (cq i.1 : ℂ)) hind

    set hh : ℤ := ((X.G.P.n' v / 2 : ℕ) : ℤ) with hhh
    have hn' : ((X.G.P.n' v : ℕ) : ℤ) = 2 * hh := by
      rw [hhh]; exact_mod_cast (Nat.two_mul_div_two_of_even (X.G.P.setting v).even).symm
    let r : I a → ℚ := fun i => (p : ℚ) ^ (hh * (volE X v j i.1.1.2 i.1.2.2 - volE X v j La₀.2 La₀'.2))
    have hsqrt : ∀ i : I a, ((Real.sqrt (GL3Theta.volP (GL3Theta.YP D P (fd.kerN j La₀) (fd.kerN (j + 1) La₀'))
        (GL3Theta.YP D P (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2))) : ℝ) : ℂ) = ((r i : ℚ) : ℂ) := by
      intro i
      have h1 := (hV _ (hqS i)).2 _ (hqS i₀)
      rw [hNN i, hNN' i, hNN i₀, hNN' i₀] at h1
      rw [h1, hn']
      have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
      have e2 : (p : ℝ) ^ (2 * hh * (volE X v j i.1.1.2 i.1.2.2 - volE X v j La₀.2 La₀'.2)) =
          ((p : ℝ) ^ (hh * (volE X v j i.1.1.2 i.1.2.2 - volE X v j La₀.2 La₀'.2))) ^ 2 := by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
      rw [e2, Real.sqrt_sq (zpow_nonneg hp.le _)]
      simp [r]
    have hzero : ∀ z, ∑ i ∈ s, (((cq i * r i : ℚ) : ℂ) * (Base.chiFac χ _ _ (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2))⁻¹) *
        kerTh B χ SS cl (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2) (xiM X fd Ξ₀ j La₀ La₀') z = 0 := by
      intro z
      rw [← Finset.sum_coe_sort s]
      rw [← hker z]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsqrt i.1]
      push_cast
      ring

    have hp0C : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    let w : I a → ℂ_[p] := fun i => E.iK (u ^ len X v j i.1.1.2 * u' ^ len X v (j + 1) i.1.2.2)
    have hw : ∀ i, w i ≠ 0 := fun i =>
      (map_ne_zero E.iK).2 (mul_ne_zero (zpow_ne_zero _ hu0) (zpow_ne_zero _ hu0'))
    have hkkE : ∀ i : I a, E.iK (kk i.1.1 i.1.2) = w i * (p : ℂ_[p]) ^ (-(hh * volE X v j i.1.1.2 i.1.2.2)) := fun i => by
      simp only [kk, w, hhh, map_mul, map_zpow₀, map_natCast]
    set Q₀ : ℂ_[p] := pPow X j La₀ La₀' * TaylorLogMetric.lamC lam (scal0 X fd χ muT j La₀ La₀') / w i₀ with hQ₀
    have hQ : ∀ i : I a, pPow X j i.1.1 i.1.2 * TaylorLogMetric.lamC lam (scal0 X fd χ muT j i.1.1 i.1.2) = Q₀ * w i := fun i => by
      have h := (hHi i).2.2.2.2.2
      rw [hQ₀, div_mul_eq_mul_div, eq_div_iff (hw i₀)]
      exact h
    have hsm : ∀ (q : ℚ) (k : X.G.Kf) (F : MvPowerSeries (X.ZA j) ℂ_[p]),
        q • (k⁻¹ • F) = ((q : ℂ_[p]) * (E.iK k)⁻¹) • F := by
      intro q k F
      rw [← Rat.cast_smul_eq_qsmul ℂ_[p], mul_smul]
      congr 1
      ext n
      rw [MvPowerSeries.coeff_smul, ← map_inv₀]
      rfl
    have hdiff : ∀ i : I a, Differentiable ℂ (kerTh B χ SS cl (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2) (xiM X fd Ξ₀ j La₀ La₀')) :=
      fun i => (hHi i).2.2.2.2.1 ▸ (hOKi i).2.2.1
    have hcoef : ∀ i : I a, TaylorLogMetric.CoefIn D (kerTh B χ SS cl (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2) (xiM X fd Ξ₀ j La₀ La₀')) TaylorLogMetric.Qbar :=
      fun i => (hHi i).2.2.2.2.1 ▸ (hOKi i).2.2.2.1
    let G : I a → MvPowerSeries (D.what₂.Tau × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) ℂ_[p] := fun i =>
      pPow X j i.1.1 i.1.2 • serP lam (fun z => (scal0 X fd χ muT j i.1.1 i.1.2 *
        (Base.chiFac χ _ _ (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2))⁻¹) *
          kerTh B χ SS cl (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2) (xiM X fd Ξ₀ j La₀ La₀') z)
    have hterm : ∀ i : I a, cq i • ((kk i.1.1 i.1.2)⁻¹ • K j i.1.1 i.1.2) = ((cq i : ℂ_[p]) * (E.iK (kk i.1.1 i.1.2))⁻¹) •
        resV (kapOf X pos j) (linSub (fun x y => c * subBG E pos fd j La₀ La₀' x y) (G i)) := fun i => by
      have hKi : K j i.1.1 i.1.2 = resV (kapOf X pos j) (linSub (fun x y => c * subBG E pos fd j La₀ La₀' x y) (G i)) := by
        have e1 : K j i.1.1 i.1.2 = resV (kapOf X pos j) (FrecG E pos fd B χ lam SS cl Ξ₀ muT c j i.1.1 i.1.2) := rfl
        rw [e1, frecG_eq, subBG_congr E pos fd j (hHi i).2.2.1 (hHi i).2.2.2.1, (hHi i).2.2.2.2.1]
      rw [hsm, hKi]
    have hysum : ∀ α, ∑ i ∈ s, ((cq i * r i : ℚ) : ℂ) * ((Base.chiFac χ _ _ (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2))⁻¹ *
        TaylorLogMetric.taylor D (kerTh B χ SS cl (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2) (xiM X fd Ξ₀ j La₀ La₀')) α) = 0 := by
      intro α
      have h1 := GlobalTheory.AlgTranslate.taylor_sum D s
        (fun i => ((cq i * r i : ℚ) : ℂ) * (Base.chiFac χ _ _ (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2))⁻¹)
        (fun i => kerTh B χ SS cl (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2) (xiM X fd Ξ₀ j La₀ La₀')) hdiff α
      have h2 : (fun z => ∑ i ∈ s, ((cq i * r i : ℚ) : ℂ) * (Base.chiFac χ _ _ (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2))⁻¹ *
          kerTh B χ SS cl (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2) (xiM X fd Ξ₀ j La₀ La₀') z) = 0 := funext hzero
      rw [h2, GlobalTheory.ThetaConj.taylor_zero] at h1
      rw [h1]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hcs : ∀ (α : D.what₂.Tau × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1) →₀ ℕ)
        (θ : TaylorLogMetric.VC D ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) → ℂ),
        MvPowerSeries.coeff α (serP lam θ) = TaylorLogMetric.lamC lam (TaylorLogMetric.taylor D θ α) := fun α θ => rfl
    have hG0 : ∑ i ∈ s, ((cq i : ℂ_[p]) * (E.iK (kk i.1.1 i.1.2))⁻¹) • G i = 0 := by
      ext α
      rw [map_sum, map_zero]
      have e1 : ∀ i ∈ s, MvPowerSeries.coeff α (((cq i : ℂ_[p]) * (E.iK (kk i.1.1 i.1.2))⁻¹) • G i) =
          Q₀ * (p : ℂ_[p]) ^ (hh * volE X v j La₀.2 La₀'.2) * TaylorLogMetric.lamC lam (((cq i * r i : ℚ) : ℂ) *
            ((Base.chiFac χ _ _ (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2))⁻¹ *
            TaylorLogMetric.taylor D (kerTh B χ SS cl (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2) (xiM X fd Ξ₀ j La₀ La₀')) α)) := by
        intro i _
        obtain ⟨-, -, -, -, hs0, hch, -, -⟩ := hOKi i
        have hT := hcoef i α
        have hchi : (Base.chiFac χ _ _ (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2))⁻¹ ∈ TaylorLogMetric.Qbar := inv_mem hch
        rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul, hcs, GlobalTheory.ThetaConj.taylor_mul D _ (hdiff i) α,
          lamC_mul lam (mul_mem hs0 hchi) hT, lamC_mul lam hs0 hchi,
          lamC_ratCast_mul lam _ (mul_mem hchi hT), lamC_mul lam hchi hT, hkkE i]
        rw [show pPow X j i.1.1 i.1.2 * (TaylorLogMetric.lamC lam (scal0 X fd χ muT j i.1.1 i.1.2) *
            TaylorLogMetric.lamC lam (Base.chiFac χ _ _ (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2))⁻¹ *
            TaylorLogMetric.lamC lam (TaylorLogMetric.taylor D (kerTh B χ SS cl (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2) (xiM X fd Ξ₀ j La₀ La₀')) α)) =
            (pPow X j i.1.1 i.1.2 * TaylorLogMetric.lamC lam (scal0 X fd χ muT j i.1.1 i.1.2)) *
            (TaylorLogMetric.lamC lam (Base.chiFac χ _ _ (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2))⁻¹ *
            TaylorLogMetric.lamC lam (TaylorLogMetric.taylor D (kerTh B χ SS cl (fd.kerN j i.1.1) (fd.kerN (j + 1) i.1.2) (xiM X fd Ξ₀ j La₀ La₀')) α)) by ring,
          hQ i]
        have hr : ((cq i * r i : ℚ) : ℂ_[p]) = cq i * (p : ℂ_[p]) ^ (hh * volE X v j i.1.1.2 i.1.2.2) *
            ((p : ℂ_[p]) ^ (hh * volE X v j La₀.2 La₀'.2))⁻¹ := by
          simp only [r]
          push_cast
          rw [mul_sub, zpow_sub₀ hp0C]
          ring
        rw [hr, zpow_neg]
        have h3 := zpow_ne_zero (hh * volE X v j i.1.1.2 i.1.2.2) hp0C
        have h4 := zpow_ne_zero (hh * volE X v j La₀.2 La₀'.2) hp0C
        field_simp [hw i]
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
      have hl0 : TaylorLogMetric.lamC lam 0 = 0 := by rw [lamC_of_mem lam (zero_mem _)]; exact map_zero lam
      rw [← lamC_sum lam s _ (fun i _ => mul_mem (ratCast_mem _) (mul_mem (inv_mem (hOKi i).2.2.2.2.2.1) (hcoef i α))),
        hysum α, hl0, mul_zero]
    calc ∑ i ∈ s, cq i • (fun i : I a => (kk i.1.1 i.1.2)⁻¹ • K j i.1.1 i.1.2) i
        = ∑ i ∈ s, ((cq i : ℂ_[p]) * (E.iK (kk i.1.1 i.1.2))⁻¹) •
            resV (kapOf X pos j) (linSub (fun x y => c * subBG E pos fd j La₀ La₀' x y) (G i)) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = resV (kapOf X pos j) (linSub (fun x y => c * subBG E pos fd j La₀ La₀' x y)
            (∑ i ∈ s, ((cq i : ℂ_[p]) * (E.iK (kk i.1.1 i.1.2))⁻¹) • G i)) := resV_linSub_sum _ _ _ _ _
      _ = 0 := by rw [hG0]; exact resV_linSub_zero _ _
  have hex := fun a => GlobalTheory.exists_addMonoidHom_of_linear_relations
    (Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) (I a) (MvPowerSeries (X.ZA j) ℂ_[p])
    (fun i => X.ind v j i.1.1.2 i.1.2.2) (fun i => (kk i.1.1 i.1.2)⁻¹ • K j i.1.1 i.1.2) (hrel a)
  refine ⟨fun a => (hex a).choose, u, u', hu, hu', fun La La' hLa hLa' => ?_⟩
  have h1 := (hex (aw X v j La La')).choose_spec ⟨(La, La'), hLa, hLa', rfl⟩
  show K j La La' = kk La La' • (hex (aw X v j La La')).choose (X.ind v j La.2 La'.2)
  rw [h1, smul_inv_smul₀ (hkk La La')]
end GlobalTheory.XiGen
