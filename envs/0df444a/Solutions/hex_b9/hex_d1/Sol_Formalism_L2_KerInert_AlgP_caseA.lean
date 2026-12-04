-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.caseA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:02:09.70147+00:00
-- url     : https://prove2.me/submissions/09346c05-3c97-43ad-abfb-c18da52dbbf8

import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_e5.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_SigmaLogDeriv2
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
import Definitions.hex_d2.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_PDeriv
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_ad.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_TorsValsFinite
import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Theorems.hex_5d.hex_1e.Thm_Formalism_L2_KerInert_AlgP_rec1
import Theorems.hex_fb.hex_9f.Thm_Formalism_L2_KerInert_AlgP_rec0
import Theorems.hex_f9.hex_aa.Thm_Formalism_L2_KerInert_AlgP_rec2
import Theorems.hex_27.hex_4b.Thm_Formalism_L2_KerInert_AlgP_coeff0_taylor0
import Theorems.hex_76.hex_75.Thm_Formalism_L2_KerInert_AlgP_coeff1_taylor0
import Theorems.hex_42.hex_23.Thm_Formalism_L2_KerInert_AlgP_analyticAt_of_eventually
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_93.hex_53.Thm_Formalism_FG_InjVAux_HasOrd_mono
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_62.hex_a9.Thm_Formalism_FG_InjVAux_HasOrd_sub
import Theorems.hex_a0.hex_0c.Thm_Formalism_FG_InvIntVAux_Low_mono
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_f0.hex_d7.Thm_Formalism_L2_KerInert_AlgP_translation_operator_analytic
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_55.hex_8f.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_sub
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_42.hex_00.Thm_Formalism_L2_Th1_E_AddThm_hasDerivAt_P
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_ad.hex_a8.Thm_Formalism_L2_Th1_F_EndoZ_T_sub
import Theorems.hex_a8.hex_86.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_hasDerivAt_P
import Theorems.hex_94.hex_79.Thm_Formalism_L2_Th1_F_IsogenyPAux_eventually_notMem
import Theorems.hex_95.hex_3a.Thm_Formalism_L2_Th1_F_OnePole_eventually_notMem
import Theorems.hex_7a.hex_83.Thm_Formalism_L2_Th1_F_PDeriv_eventually_notMem
import Theorems.hex_9a.hex_3d.Thm_Formalism_L2_Th1_F_PDeriv_hasDerivAt_P
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_6b.hex_b8.Thm_Formalism_L2_Th1_F_Taylor_taylor0_add
import Theorems.hex_06.hex_cc.Thm_Formalism_L2_Th1_F_Taylor_taylor0_congr
import Theorems.hex_c0.hex_9a.Thm_Formalism_L2_Th1_F_Taylor_taylor0_const
import Theorems.hex_be.hex_16.Thm_Formalism_L2_Th1_F_Taylor_taylor0_deriv
import Theorems.hex_62.hex_32.Thm_Formalism_L2_Th1_F_Taylor_taylor0_mul
import Theorems.hex_8c.hex_4d.Thm_Formalism_L2_Th1_F_ThreeTermRelation_eventually_notMem
import Theorems.hex_80.hex_95.Thm_Formalism_L2_Th1_F_Universal_IsU_mul
import Theorems.hex_d9.hex_86.Thm_Formalism_L2_Th1_F_pSecond
import Theorems.hex_5e.hex_d0.Thm_Formalism_L2_Th1_F_th0Basic
import Theorems.hex_9b.hex_40.Thm_Formalism_L2_Th1_F_th0LogDeriv
import Theorems.hex_12.hex_94.Thm_Formalism_L2_Th1_F_zetaHasDeriv
import Theorems.hex_64.hex_3f.Thm_Formalism_LT_CoeffP_Bd_mono
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_28.hex_bc.Thm_Formalism_LT_InvIntP_Low_mono
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_e9.hex_ce.Thm_Formalism_LT_InvIntP_Low_sub
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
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
import Theorems.hex_d9.hex_d0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_mul
import Theorems.hex_8b.hex_ff.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_sub
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_8c.hex_23.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_sub
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_25.hex_ed.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_sub
import Theorems.hex_fa.hex_81.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_const_mul
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_d2.hex_9a.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_sub
import Theorems.hex_e0.hex_5f.Thm_ReciprocityTheory_ChartRestriction_L1_LeadAt_mul
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul
import Theorems.hex_b8.hex_34.Thm_ReciprocityTheory_ChartRestriction_L1_eventually_notMem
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
import Theorems.hex_e8.hex_10.Thm_UpperTheory_MUQ_add_const
import Theorems.hex_ff.hex_da.Thm_UpperTheory_MU_add_const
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
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (L : PeriodPair) (ω₀ s : ℂ) (hω : ω₀ ∈ L.lattice) (hh : ω₀ / 2 ∉ L.lattice)
    (hu : s + ω₀ / 2 ∉ L.lattice) (M : IntermediateField ℚ ℂ) (h2 : L.g₂ ∈ M) (hs2 : s2 L ∈ M)
    (hp : L.weierstrassP (s + ω₀ / 2) ∈ M) (hp' : L.derivWeierstrassP (s + ω₀ / 2) ∈ M)
    (hg0 : opU L s (th0 L (ω₀ / 2)) 0 ∈ M) (hd0 : deriv (opU L s (th0 L (ω₀ / 2))) 0 ∈ M) :
    CoefIn1 (opU L s (th0 L (ω₀ / 2))) M := by
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z + (s + ω₀ / 2) ∉ L.lattice := by
    have h1 := PDeriv.eventually_notMem L hu
    have h2 : Filter.Tendsto (fun z : ℂ => z + (s + ω₀ / 2)) (𝓝 0) (𝓝 (s + ω₀ / 2)) :=
      (continuous_add_const (s + ω₀ / 2)).tendsto' 0 _ (by simp)
    exact h2.eventually h1
  have hthd : Differentiable ℂ (th0 L (ω₀ / 2)) := (th0Basic L ω₀ hω hh).1
  let v : ℂ → ℂ := fun z => wZeta L (z + (s + ω₀ / 2)) - wZeta L (ω₀ / 2) - s2 L * (z + s)
    - (Real.pi : ℂ) * (conj s / (area L : ℂ))
  let w : ℂ → ℂ := fun z => L.weierstrassP (z + (s + ω₀ / 2))
  have eg : opU L s (th0 L (ω₀ / 2)) = fun y => th0 L (ω₀ / 2) (y + s) *
      Complex.exp (-(Real.pi : ℂ) * herm L y s - (Real.pi : ℂ) * herm L s s / 2) := rfl

  have hG : ∀ z, z + (s + ω₀ / 2) ∉ L.lattice →
      HasDerivAt (opU L s (th0 L (ω₀ / 2))) (v z * opU L s (th0 L (ω₀ / 2)) z) z := by
    intro z hz
    have hz' : z + s + ω₀ / 2 ∉ L.lattice := by rwa [add_assoc]
    have h1 : HasDerivAt (fun y => th0 L (ω₀ / 2) (y + s))
        ((wZeta L (z + s + ω₀ / 2) - wZeta L (ω₀ / 2) - s2 L * (z + s)) * th0 L (ω₀ / 2) (z + s)) z :=
      (th0LogDeriv L ω₀ (z + s) hω hh hz').comp_add_const z s
    have h2 : HasDerivAt (fun y : ℂ => -(Real.pi : ℂ) * herm L y s - (Real.pi : ℂ) * herm L s s / 2)
        (-(Real.pi : ℂ) * (1 * conj s / (area L : ℂ))) z := by
      unfold herm
      exact ((((hasDerivAt_id z).mul_const (conj s)).div_const (area L : ℂ)).const_mul (-(Real.pi : ℂ))).sub_const _
    have h3 := h1.mul h2.cexp
    rw [eg]
    refine h3.congr_deriv ?_
    simp only [v]
    rw [show z + (s + ω₀ / 2) = z + s + ω₀ / 2 by ring]
    ring
  have hV : ∀ z, z + (s + ω₀ / 2) ∉ L.lattice →
      HasDerivAt v (-(L.weierstrassP (z + (s + ω₀ / 2))) - s2 L * 1 - 0) z := by
    intro z hz
    have h1 := (zetaHasDeriv L (z + (s + ω₀ / 2)) hz).comp_add_const z (s + ω₀ / 2)
    have h2 := ((hasDerivAt_id z).add_const s).const_mul (s2 L)
    exact ((h1.sub_const (wZeta L (ω₀ / 2))).sub h2).sub (hasDerivAt_const z _)
  have hW : ∀ z, z + (s + ω₀ / 2) ∉ L.lattice → HasDerivAt w (L.derivWeierstrassP (z + (s + ω₀ / 2))) z :=
    fun z hz => (PDeriv.hasDerivAt_P L hz).comp_add_const z (s + ω₀ / 2)
  have hW2 : ∀ z, z + (s + ω₀ / 2) ∉ L.lattice →
      HasDerivAt (fun y => L.derivWeierstrassP (y + (s + ω₀ / 2)))
        (6 * L.weierstrassP (z + (s + ω₀ / 2)) ^ 2 - L.g₂ / 2) z :=
    fun z hz => (pSecond L (z + (s + ω₀ / 2)) hz).comp_add_const z (s + ω₀ / 2)

  have hgA : AnalyticAt ℂ (opU L s (th0 L (ω₀ / 2))) 0 := translation_operator_analytic L s hthd 0 (Set.mem_univ _)
  have hvA : AnalyticAt ℂ v 0 := analyticAt_of_eventually (hev.mono fun z hz => (hV z hz).differentiableAt)
  have hwA : AnalyticAt ℂ w 0 := analyticAt_of_eventually (hev.mono fun z hz => (hW z hz).differentiableAt)

  have TG : PowerSeries.derivative ℂ (taylor0 (opU L s (th0 L (ω₀ / 2)))) =
      taylor0 v * taylor0 (opU L s (th0 L (ω₀ / 2))) := by
    rw [← Taylor.taylor0_deriv, ← Taylor.taylor0_mul hvA hgA]
    exact Taylor.taylor0_congr (hev.mono fun z hz => (hG z hz).deriv)
  have TV : PowerSeries.derivative ℂ (taylor0 v) = PowerSeries.C (-1 : ℂ) * taylor0 w + PowerSeries.C (-(s2 L)) := by
    rw [← Taylor.taylor0_deriv]
    have e1 := Taylor.taylor0_add (f := fun z => (-1 : ℂ) * w z) (g := fun _ => -(s2 L))
      (analyticAt_const.mul hwA) analyticAt_const
    rw [Taylor.taylor0_mul analyticAt_const hwA, Taylor.taylor0_const, Taylor.taylor0_const] at e1
    rw [← e1]
    refine Taylor.taylor0_congr (hev.mono fun z hz => ?_)
    rw [(hV z hz).deriv]
    simp only [w]
    ring
  have hdw : ∀ᶠ z in 𝓝 (0 : ℂ), deriv w z = L.derivWeierstrassP (z + (s + ω₀ / 2)) :=
    hev.mono fun z hz => (hW z hz).deriv
  have hdw' : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ᶠ y in 𝓝 z, deriv w y = L.derivWeierstrassP (y + (s + ω₀ / 2)) :=
    hdw.eventually_nhds
  have TW : PowerSeries.derivative ℂ (PowerSeries.derivative ℂ (taylor0 w)) =
      PowerSeries.C (6 : ℂ) * (taylor0 w * taylor0 w) + PowerSeries.C (-(L.g₂ / 2)) := by
    rw [← Taylor.taylor0_deriv, ← Taylor.taylor0_deriv]
    have e1 := Taylor.taylor0_add (f := fun z => (6 : ℂ) * (w z * w z)) (g := fun _ => -(L.g₂ / 2))
      (analyticAt_const.mul (hwA.mul hwA)) analyticAt_const
    rw [Taylor.taylor0_mul (f := fun _ => (6 : ℂ)) (g := fun z => w z * w z) analyticAt_const (hwA.mul hwA),
      Taylor.taylor0_mul hwA hwA, Taylor.taylor0_const, Taylor.taylor0_const] at e1
    rw [← e1]
    refine Taylor.taylor0_congr ((hev.and hdw').mono fun z hz => ?_)
    rw [Filter.EventuallyEq.deriv_eq hz.2, (hW2 z hz.1).deriv]
    simp only [w]
    ring

  have hu0 : (0 : ℂ) + (s + ω₀ / 2) ∉ L.lattice := by rwa [zero_add]
  have hg0ne : opU L s (th0 L (ω₀ / 2)) 0 ≠ 0 := by
    rw [eg]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    intro h0
    apply hu
    have := ((th0Basic L ω₀ hω hh).2.2.2.1 (0 + s)).1 h0
    rwa [zero_add] at this
  have hv0 : v 0 ∈ M := by
    have e := (hG 0 hu0).deriv
    have : v 0 = deriv (opU L s (th0 L (ω₀ / 2))) 0 / opU L s (th0 L (ω₀ / 2)) 0 := by
      rw [e, mul_div_cancel_right₀ _ hg0ne]
    rw [this]
    exact div_mem hd0 hg0
  have hWc : ∀ n, PowerSeries.coeff n (taylor0 w) ∈ M := by
    refine rec2 M _ _ (neg_mem (div_mem h2 ?_)) TW ?_ ?_
    · have := natCast_mem M 2
      simpa using this
    · rw [coeff0_taylor0]
      simp only [w, zero_add]
      exact hp
    · rw [coeff1_taylor0, (hW 0 hu0).deriv, zero_add]
      exact hp'
  have hVc : ∀ n, PowerSeries.coeff n (taylor0 v) ∈ M := by
    refine rec0 M _ _ TV ?_ ?_
    · intro k
      rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C]
      refine add_mem (mul_mem (neg_mem (one_mem _)) (hWc k)) ?_
      split_ifs
      · exact neg_mem hs2
      · exact zero_mem _
    · rw [coeff0_taylor0]
      exact hv0
  intro k
  refine rec1 M _ _ TG hVc ?_ k
  rw [coeff0_taylor0]
  exact hg0
end Formalism.L2.KerInert.AlgP
