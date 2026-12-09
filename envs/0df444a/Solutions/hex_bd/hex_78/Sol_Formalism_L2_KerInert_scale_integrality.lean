-- Prove2me | solution 1 for Formalism.L2.KerInert.scale_integrality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T00:01:13.289044+00:00
-- url     : https://prove2.me/submissions/c4513ce2-7c4e-4538-83ac-22f462dab4b4

import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_c4.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ConstantCoeffInVarEqZero
import Definitions.hex_0d.hex_d3.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_CoeffSubstLgFOfDegreeOne
import Definitions.hex_e0.hex_37.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_ScaledNorms_GcmHostPf
import Definitions.hex_ad.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMScale
import Theorems.hex_8f.hex_29.Thm_Formalism_L2_KerInert_MMScale_thetaU_smul
import Theorems.hex_1d.hex_33.Thm_Formalism_L2_KerInert_MMScale_stdData_cm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_42.hex_2f.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLaws_constantCoeff_lgF
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_aa.hex_3a.Thm_Formalism_L2_DIV_C_X_blockFour_smul
import Theorems.hex_c4.hex_9f.Thm_Formalism_L2_DIV_C_X_gcm_alphaQ_scale
import Theorems.hex_6b.hex_8b.Thm_Formalism_L2_DIV_C_X_gcm_dualLat_scale
import Theorems.hex_8c.hex_5c.Thm_Formalism_L2_DIV_C_X_gcm_imgLat_scale
import Theorems.hex_80.hex_8f.Thm_Formalism_L2_DIV_C_X_gcm_kernel4_scale
import Theorems.hex_c7.hex_14.Thm_Formalism_L2_DIV_C_X_gcm_matH_scale
import Theorems.hex_ba.hex_34.Thm_Formalism_L2_DIV_C_X_gcm_mem_map_smul
import Theorems.hex_d4.hex_31.Thm_Formalism_L2_DIV_C_X_gcm_opU_scale
import Theorems.hex_b6.hex_ff.Thm_Formalism_L2_DIV_C_X_gcm_relIdx_map_smul
import Theorems.hex_3e.hex_8e.Thm_Formalism_L2_DIV_C_X_gcm_scalePair_scalePair
import Theorems.hex_fd.hex_8d.Thm_Formalism_L2_DIV_C_X_gcm_stdH_scale
import Theorems.hex_92.hex_10.Thm_Formalism_L2_DIV_C_X_gcm_stdLat_scale
import Theorems.hex_29.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_betaSemi
import Theorems.hex_6a.hex_a3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_betaStd
import Theorems.hex_93.hex_c4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_half
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_0b.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_stdOK
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a3.hex_c4.Thm_Formalism_L2_KerInert_Kap_kap_odd
import Theorems.hex_9d.hex_04.Thm_Formalism_L2_KerInert_Kap_kap_selfDual_lamM
import Theorems.hex_45.hex_e5.Thm_Formalism_L2_KerInert_Kap_kap_stable_lamM
import Theorems.hex_66.hex_a1.Thm_Formalism_L2_KerInert_ReBase_theta_change_of_base
import Theorems.hex_50.hex_e1.Thm_Formalism_L2_Ker_Base_half_not_mem
import Theorems.hex_0e.hex_5b.Thm_Formalism_L2_Ker_Base_stdOK
import Theorems.hex_f5.hex_c9.Thm_Formalism_L2_Ker_Base_thMM_spec
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_f7.hex_a2.Thm_Formalism_L2_Th1_E_Joints_joint
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_3e.hex_5d.Thm_Formalism_L2_Th1_F_homogeneity
import Theorems.hex_64.hex_15.Thm_Formalism_L2_Th1_H_CmData_stdData_cm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_62.hex_e6.Thm_Formalism_L2_Th1_H_opUAnalytic
import Theorems.hex_f3.hex_f9.Thm_Formalism_L2_Th1_Top_InhA_joint
import Theorems.hex_d7.hex_05.Thm_Formalism_L2_Th1_Top_kappa_integral
import Theorems.hex_f3.hex_a8.Thm_Formalism_L2_Th1_Top_local_kappa_shape_holds
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_65.hex_27.Thm_P2M_Formalism_L2_Th1_H_product_theta_mem__287cef1bc27a
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
import Theorems.hex_77.hex_b2.Thm_PI_GoodTwo_HalfW_half
import Theorems.hex_b0.hex_07.Thm_PI_KLW_Pair_half
import Theorems.hex_36.hex_97.Thm_PI_TwoDivisibility_half_not_mem
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.L2.Ker Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (CmOK cmL matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual StdData Th alphaQ kernel4 tens4)
open Formalism.L2.DIV.C.X (gcm_mem_map_smul gcm_relIdx_map_smul gcm_opU_scale gcm_alphaQ_scale gcm_dualLat_scale gcm_matH_scale
  blockFour_smul gcm_stdH_scale gcm_stdLat_scale gcm_imgLat_scale gcm_scalePair_scalePair gcm_kernel4_scale)
namespace Formalism.L2.KerInert
theorem _root_.solution : ScaleInt := by
  intro D cc δ B hcc hδ p _ h5 hj ι c hc g2 g3 ε s2 hLT hg2 hg3 hdisc hε hth g₁ e hI σ hσ hN γ B' hFr t N hN0 hpN ht
  obtain ⟨hiso, hndvd, i2, he, hten⟩ := hI
  obtain ⟨a₀, gg, b₀, c₀, ha, hd, hl, B'', hcm, -, hIs, hlat, -, -, -, hω, -, -⟩ :=
    ReBase.theta_change_of_base D cc δ B hcc
  have i1 : relIdx (stdLat B.L (Fin 4 × D.what₂.Tau))
      (imgLat (g₁ : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM)) ≠ 0 := by
    intro h0
    exact hndvd (h0 ▸ dvd_zero p)

  have hLB : B.L.lattice = (cmL a₀ b₀ D.host.d ha hd ((gg : ℂ) * δ) hl).lattice := by
    rw [← hlat, hIs.1]
  have hωB : (B.ω₀ - (gg : ℂ) * δ * a₀) / 2 ∈ (cmL a₀ b₀ D.host.d ha hd ((gg : ℂ) * δ) hl).lattice := by
    rw [← hIs.2, ← hIs.1, hlat]
    exact hω
  have hsd := Kap.kap_selfDual_lamM B hcc hδ
  have hst := Kap.kap_stable_lamM B b₀ (Kap.kap_odd hcm)

  have S1 : StdData B.L B.ω₀ (hOne B.L D.what₂.Tau) B.lamM
      (alphaQ (Real.sqrt D.host.d / 2) (matH (hOne B.L D.what₂.Tau)))
      (alphaQ (Real.sqrt D.host.d / 2) (stdH B.L (Fin 4 × D.what₂.Tau))) g₁ :=
    MMScale.stdData_cm ha hd hl hcm hLB hωB (Base.half_not_mem B) _ _ g₁ hiso hsd hst i1 i2

  have hH' := gcm_matH_scale c (hOne B.L D.what₂.Tau)
  have hcmL : cmL a₀ b₀ D.host.d ha hd ((gg : ℂ) * δ * c) (mul_ne_zero hl hc) =
      Formalism.L2.Th1.F.scalePair (cmL a₀ b₀ D.host.d ha hd ((gg : ℂ) * δ) hl) c hc :=
    (gcm_scalePair_scalePair _ ((gg : ℂ) * δ) c hl hc).symm
  have hL2 : (Formalism.L2.Th1.F.scalePair B.L c hc).lattice =
      (cmL a₀ b₀ D.host.d ha hd ((gg : ℂ) * δ * c) (mul_ne_zero hl hc)).lattice := by
    rw [hcmL]
    ext z
    rw [(Formalism.L2.Th1.F.homogeneity _ c hc).1, (Formalism.L2.Th1.F.homogeneity _ c hc).1, hLB]
  have hω2 : (c * B.ω₀ - (gg : ℂ) * δ * c * a₀) / 2 ∈
      (cmL a₀ b₀ D.host.d ha hd ((gg : ℂ) * δ * c) (mul_ne_zero hl hc)).lattice := by
    rw [hcmL, (Formalism.L2.Th1.F.homogeneity _ c hc).1]
    have e1 : c⁻¹ * ((c * B.ω₀ - (gg : ℂ) * δ * c * a₀) / 2) = (B.ω₀ - (gg : ℂ) * δ * a₀) / 2 := by
      field_simp
    rw [e1]
    exact hωB
  have hn2 : c * B.ω₀ / 2 ∉ (Formalism.L2.Th1.F.scalePair B.L c hc).lattice := by
    rw [(Formalism.L2.Th1.F.homogeneity _ c hc).1]
    have e1 : c⁻¹ * (c * B.ω₀ / 2) = B.ω₀ / 2 := by
      field_simp
    rw [e1]
    exact Base.half_not_mem B
  have hiso2 : IsIsom (matH (blk4 (((Complex.normSq c : ℝ) : ℂ)⁻¹ • hOne B.L D.what₂.Tau)))
      (stdH (Formalism.L2.Th1.F.scalePair B.L c hc) (Fin 4 × D.what₂.Tau))
      (g₁ : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) := by
    intro x y
    rw [gcm_stdH_scale, blockFour_smul, gcm_matH_scale]
    have := hiso (c⁻¹ • x) (c⁻¹ • y)
    rw [map_smul (g₁ : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) c⁻¹ x,
      map_smul (g₁ : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) c⁻¹ y] at this
    exact this
  have hsd2 : IsSelfDual (matH (((Complex.normSq c : ℝ) : ℂ)⁻¹ • hOne B.L D.what₂.Tau))
      (B.lamM.map (DistribSMul.toAddMonoidHom (D.what₂.Tau → ℂ) c)) := by
    show Formalism.L2.Th1.H.dualLat _ _ = _
    rw [gcm_dualLat_scale hc hH', hsd]
  have hst2 : ∀ x ∈ B.lamM.map (DistribSMul.toAddMonoidHom (D.what₂.Tau → ℂ) c),
      Formalism.L2.Th1.F.cmTheta b₀ D.host.d • x ∈ B.lamM.map (DistribSMul.toAddMonoidHom (D.what₂.Tau → ℂ) c) := by
    intro x hx
    rw [gcm_mem_map_smul hc] at hx ⊢
    rw [smul_comm]
    exact hst _ hx
  have j1 : relIdx (stdLat (Formalism.L2.Th1.F.scalePair B.L c hc) (Fin 4 × D.what₂.Tau))
      (imgLat (g₁ : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ))
        (pow4 (B.lamM.map (DistribSMul.toAddMonoidHom (D.what₂.Tau → ℂ) c)))) =
      relIdx (stdLat B.L (Fin 4 × D.what₂.Tau))
        (imgLat (g₁ : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM)) := by
    rw [gcm_stdLat_scale, gcm_imgLat_scale _ hc, gcm_relIdx_map_smul hc]
  have j2 : relIdx (imgLat (g₁ : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ))
        (pow4 (B.lamM.map (DistribSMul.toAddMonoidHom (D.what₂.Tau → ℂ) c))))
      (stdLat (Formalism.L2.Th1.F.scalePair B.L c hc) (Fin 4 × D.what₂.Tau)) =
      relIdx (imgLat (g₁ : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM))
        (stdLat B.L (Fin 4 × D.what₂.Tau)) := by
    rw [gcm_stdLat_scale, gcm_imgLat_scale _ hc, gcm_relIdx_map_smul hc]
  have S2 := MMScale.stdData_cm ha hd (mul_ne_zero hl hc) hcm hL2 hω2 hn2 _ _ g₁ hiso2 hsd2 hst2
    (j1 ▸ i1) (j2 ▸ i2)

  have hspec := B.thMM_spec (B.stdOK hcc hδ)
  have hmem : B.thMM ∈ Th (matH (hOne B.L D.what₂.Tau)) (alphaQ (Real.sqrt D.host.d / 2) (matH (hOne B.L D.what₂.Tau)))
      B.lamM := hspec.1
  have hmem2 : (fun x => B.thMM (c⁻¹ • x)) ∈ Th (matH (((Complex.normSq c : ℝ) : ℂ)⁻¹ • hOne B.L D.what₂.Tau))
      (alphaQ (Real.sqrt D.host.d / 2) (matH (((Complex.normSq c : ℝ) : ℂ)⁻¹ • hOne B.L D.what₂.Tau)))
      (B.lamM.map (DistribSMul.toAddMonoidHom (D.what₂.Tau → ℂ) c)) := by
    refine ⟨fun z _ => ?_, fun x hx z => ?_⟩
    · have hlin : AnalyticAt ℂ (fun w : D.what₂.Tau → ℂ => c⁻¹ • w) z :=
        (analyticAt_id (𝕜 := ℂ)).const_smul (c := c⁻¹)
      exact AnalyticAt.comp (f := fun w : D.what₂.Tau → ℂ => c⁻¹ • w) (hmem.1 (c⁻¹ • z) (Set.mem_univ _)) hlin
    · show alphaQ _ (matH _) x * Formalism.L2.Th1.H.opU (matH _) x (fun w => B.thMM (c⁻¹ • w)) z = B.thMM (c⁻¹ • z)
      rw [gcm_alphaQ_scale hH', gcm_opU_scale hH']
      exact hmem.2 _ ((gcm_mem_map_smul hc B.lamM x).1 hx) _
  have hF1 := (Formalism.L2.Th1.H.product_theta_mem' _ B.ω₀ (Fin 4 × D.what₂.Tau) S1.per S1.half _ S1.betaStd).1.2
  have hten2 : tens4 (fun x => B.thMM (c⁻¹ • x)) = e • kernel4 (Formalism.L2.Th1.F.scalePair B.L c hc) (c * B.ω₀)
      (B.lamM.map (DistribSMul.toAddMonoidHom (D.what₂.Tau → ℂ) c))
      (alphaQ (Real.sqrt D.host.d / 2) (stdH (Formalism.L2.Th1.F.scalePair B.L c hc) (Fin 4 × D.what₂.Tau))) g₁ := by
    funext z
    have ht0 : tens4 (fun x => B.thMM (c⁻¹ • x)) z = tens4 B.thMM (c⁻¹ • z) := rfl
    rw [ht0, hten, Pi.smul_apply, Pi.smul_apply, gcm_kernel4_scale _ c hc _ _ B.lamM g₁ S1.betaSemi hF1 i1]
    rfl
  have ht2 : (N : ℂ) • (c • t) ∈ B.lamM.map (DistribSMul.toAddMonoidHom (D.what₂.Tau → ℂ) c) := by
    rw [gcm_mem_map_smul hc, smul_comm, inv_smul_smul₀ hc]
    exact ht

  have hK := Formalism.L2.Th1.Top.local_kappa_shape_holds p h5 _ ι g2 g3 ε s2 hLT hg2 hg3 hdisc hε hth (c * B.ω₀) S2.per S2.half
    D.what₂.Tau _ _ _ _ g₁ S2 (by rw [j1]; exact hndvd) e he _ hmem2 hten2 (c • t) N hN0 hpN ht2 σ γ B' hFr
  obtain ⟨σ0, F, -, -, -, -, -, hF, -⟩ := Formalism.L2.Th1.Top.InhA.joint p h5 1 0 0
  have hInt := Formalism.L2.Th1.Top.kappa_integral p h5 g2 g3 ε s2 hg2 hg3 hε hth σ hσ F hF hN D.what₂.Tau _ γ hFr.1 hK

  have hGan : AnalyticAt ℂ (Formalism.L2.Th1.H.opU (matH (hOne B.L D.what₂.Tau)) t B.thMM) 0 :=
    Formalism.L2.Th1.H.opUAnalytic (D.what₂.Tau → ℂ) (matH (hOne B.L D.what₂.Tau)) t B.thMM hmem.1 0 (Set.mem_univ _)
  have hfun : Formalism.L2.Th1.H.opU (matH (((Complex.normSq c : ℝ) : ℂ)⁻¹ • hOne B.L D.what₂.Tau)) (c • t)
      (fun x => B.thMM (c⁻¹ • x)) = fun z => Formalism.L2.Th1.H.opU (matH (hOne B.L D.what₂.Tau)) t B.thMM (c⁻¹ • z) := by
    funext z
    rw [gcm_opU_scale hH', inv_smul_smul₀ hc]
  have hread : Formalism.L2.Th1.Top.thetaH p ι B' (((Complex.normSq c : ℝ) : ℂ)⁻¹ • hOne B.L D.what₂.Tau) (c • t)
      (fun x => B.thMM (c⁻¹ • x)) =
      ReadTh1 p (fun τ j => (ι c)⁻¹ * B' τ j)
        (MvPowerSeries.map (ι : ℂ →+* ℂ_[p])
          (Formalism.L2.Th1.H.taylorMv (Formalism.L2.Th1.H.opU (matH (hOne B.L D.what₂.Tau)) t B.thMM))) := by
    unfold Formalism.L2.Th1.Top.thetaH ReadTh1
    rw [hfun, MMScale.thetaU_smul (ι : ℂ →+* ℂ_[p]) (Formalism.InvariantFactorPaths.G7.FormalGroupLaws.constantCoeff_lgF p (by omega)) B' c⁻¹ _ hGan]
    simp only [RingEquiv.coe_toRingHom, map_inv₀]
  rw [← hread]
  exact hInt
end Formalism.L2.KerInert
