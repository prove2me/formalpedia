-- Prove2me | solution 1 for GlobalTheory.T.theta_generators_least_value_over_level_prime
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:30:41.225577+00:00
-- url     : https://prove2.me/submissions/fc55a40f-f1aa-4475-8468-a0f2a72567f8

import Mathlib
import Definitions.hex_38.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaGeneratorsLeastValueOverLevelPrime
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_b7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaGeneratorsLeastValueOverLevelPrimeStatement
import Definitions.hex_32.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsBoxFamilyPowerDegree
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Theorems.hex_12.hex_af.Thm_Formalism_L2_Pj_embK_coe
import Theorems.hex_12.hex_b1.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_exists_pullSec
import Theorems.hex_10.hex_e8.Thm_GlobalTheory_AlphaForm_nrm_mul_nrm
import Theorems.hex_3a.hex_5f.Thm_GlobalTheory_AlphaForm_totalDegree_harm
import Theorems.hex_74.hex_be.Thm_GlobalTheory_BoxExpansion_isoRel_of_val
import Theorems.hex_9b.hex_67.Thm_GlobalTheory_BoxExpansion_isoRel_val
import Theorems.hex_b8.hex_e9.Thm_GlobalTheory_BoxFamScalar_box_sval
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_b4.hex_3c.Thm_GlobalTheory_BoxFrame_dvd_iff
import Theorems.hex_b9.hex_24.Thm_GlobalTheory_BoxFrame_dvd_of_pull_eq_zero
import Theorems.hex_bf.hex_6a.Thm_GlobalTheory_BoxFrame_exists_pull_ne_zero
import Theorems.hex_25.hex_f9.Thm_GlobalTheory_BoxPhi_phiRel_box
import Theorems.hex_a5.hex_4b.Thm_GlobalTheory_BoxPull_main
import Theorems.hex_6b.hex_7e.Thm_GlobalTheory_BoxQk_exists_boxGt
import Theorems.hex_39.hex_44.Thm_GlobalTheory_BoxQk_omL_one
import Theorems.hex_8a.hex_f9.Thm_GlobalTheory_BoxQk_pt_ext
import Theorems.hex_43.hex_7a.Thm_GlobalTheory_BoxQk_th_box
import Theorems.hex_dc.hex_dd.Thm_GlobalTheory_ColumnSplit_val_eq_zero_of_pow_eq_one
import Theorems.hex_54.hex_f9.Thm_GlobalTheory_ConstFam_expandsAt_add
import Theorems.hex_e5.hex_6e.Thm_GlobalTheory_ConstFam_expandsAt_smul
import Theorems.hex_7a.hex_b1.Thm_GlobalTheory_ConstFam_resF_injective
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_a6.hex_a1.Thm_GlobalTheory_FamFree_exists_fam_single
import Theorems.hex_95.hex_50.Thm_GlobalTheory_FieldBaseChange_expandsG_bijective
import Theorems.hex_25.hex_f3.Thm_GlobalTheory_FramedBaseChange_cancel
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_FramedBaseChange_isPullSec
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_6a.hex_92.Thm_GlobalTheory_GeneratorFrame_exists_spanning
import Theorems.hex_ae.hex_59.Thm_GlobalTheory_GeneratorFrame_gs_isoMaps
import Theorems.hex_88.hex_23.Thm_GlobalTheory_GeneratorFrame_secLin_of_secScal
import Theorems.hex_74.hex_6e.Thm_GlobalTheory_GermBasic_main
import Theorems.hex_1f.hex_ad.Thm_GlobalTheory_GermDiv_cst_zero
import Theorems.hex_f5.hex_8e.Thm_GlobalTheory_GroupExpansionLinear_expandsG_sum
import Theorems.hex_e4.hex_df.Thm_GlobalTheory_IndivisibleSection_exists_pull_val
import Theorems.hex_05.hex_7c.Thm_GlobalTheory_IndivisibleSection_exists_secBGenerates
import Theorems.hex_02.hex_d4.Thm_GlobalTheory_IndivisibleSection_secBGenerates_of_not_dvd
import Theorems.hex_d3.hex_f2.Thm_GlobalTheory_IndivisibleSection_secIsMul_of_sval
import Theorems.hex_98.hex_eb.Thm_GlobalTheory_IndivisibleSection_sval_of_secIsMul
import Theorems.hex_2e.hex_4a.Thm_GlobalTheory_IntegralBox_eq_zero_of_generic
import Theorems.hex_95.hex_a9.Thm_GlobalTheory_IntegralBox_exists_test
import Theorems.hex_91.hex_01.Thm_GlobalTheory_IntegralBox_sval_comb
import Theorems.hex_f7.hex_8b.Thm_GlobalTheory_IntegralBox_sval_pullBC
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_81.hex_38.Thm_GlobalTheory_IntegralTate_nonempty_tateIso_pull
import Theorems.hex_02.hex_85.Thm_GlobalTheory_LevelFibre_exists_spMap
import Theorems.hex_94.hex_b4.Thm_GlobalTheory_LevelFibre_exists_tate_push_comm
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_b5.hex_a2.Thm_GlobalTheory_LevelPrimePoint_exists_minor_harm
import Theorems.hex_e8.hex_8d.Thm_GlobalTheory_LevelPrimePoint_exists_sec_cast
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_LevelPrimePoint_exists_val_le
import Theorems.hex_60.hex_80.Thm_GlobalTheory_LevelPrimePoint_nval_add_le
import Theorems.hex_ee.hex_54.Thm_GlobalTheory_LevelPrimePoint_val_eq_vV
import Theorems.hex_43.hex_c9.Thm_GlobalTheory_LevelPrimePoint_val_nonneg_of_ringOfIntegers
import Theorems.hex_3c.hex_60.Thm_GlobalTheory_OneColTranslate_pow_eq_one_of_act
import Theorems.hex_17.hex_af.Thm_GlobalTheory_PairingLinear_exists_germ_linearMap
import Theorems.hex_b0.hex_c4.Thm_GlobalTheory_PowGerm_boxGermSt_holds
import Theorems.hex_a1.hex_05.Thm_GlobalTheory_PowGerm_frame1St_holds
import Theorems.hex_35.hex_a3.Thm_GlobalTheory_PowGerm_frameNSt_holds
import Theorems.hex_20.hex_95.Thm_GlobalTheory_PowGerm_nabJet
import Theorems.hex_61.hex_3b.Thm_GlobalTheory_ProdTorsion_qkToAk_box
import Theorems.hex_28.hex_7d.Thm_GlobalTheory_PsiWZeroProd_main
import Theorems.hex_80.hex_05.Thm_GlobalTheory_PtTie_addVal_eq_zero_of_pow_eq_one
import Theorems.hex_82.hex_4c.Thm_GlobalTheory_PtTie_addVal_prod_eq_zero
import Theorems.hex_30.hex_0d.Thm_GlobalTheory_PtTie_boxSer_smul
import Theorems.hex_c3.hex_b0.Thm_GlobalTheory_PullIntegral_sval_of_secScal
import Theorems.hex_3a.hex_c5.Thm_GlobalTheory_PullLin_exists_pull_linearMap
import Theorems.hex_03.hex_91.Thm_GlobalTheory_SectionBaseChange_mem_nonzeroLocus
import Theorems.hex_1a.hex_07.Thm_GlobalTheory_SymActExpansion_exists_isos
import Theorems.hex_ec.hex_8c.Thm_GlobalTheory_SymActExpansion_isoCast_isGen
import Theorems.hex_d4.hex_5f.Thm_GlobalTheory_T_depthBelowOne_of_hodgeTate_chart_form
import Theorems.hex_da.hex_5c.Thm_GlobalTheory_T_exists_algClosed_valuedField_over_completeDVR
import Theorems.hex_2d.hex_2c.Thm_GlobalTheory_T_exists_levelPoint_eq_of_killedByHalfLevel
import Theorems.hex_e4.hex_b7.Thm_GlobalTheory_T_exists_mulEquiv_uniformisedPoints_universal
import Theorems.hex_9a.hex_ae.Thm_GlobalTheory_T_exists_productData_copies_trivialisation_valuation
import Theorems.hex_1c.hex_45.Thm_GlobalTheory_T_exists_translated_normalisedPullback_section
import Theorems.hex_b7.hex_b8.Thm_GlobalTheory_T_expansion_integralSection_integral_noetherianLocal
import Theorems.hex_e6.hex_43.Thm_GlobalTheory_T_expansion_of_integral_section_is_integral
import Theorems.hex_5c.hex_a8.Thm_GlobalTheory_T_finiteOrder_thetaOperators_ratio_rootOfUnity
import Theorems.hex_48.hex_41.Thm_GlobalTheory_T_harmonicConnectionValue_baseChange_field
import Theorems.hex_c9.hex_09.Thm_GlobalTheory_T_harmonic_value_normalised_pullback_chain_rule
import Theorems.hex_ce.hex_6e.Thm_GlobalTheory_T_normalisedPullback_section_expands_family
import Theorems.hex_09.hex_b1.Thm_GlobalTheory_T_normalizedPullback_conjugate_translate_eq_translate_level
import Theorems.hex_e3.hex_54.Thm_GlobalTheory_T_pointStatements_on_copies_hold
import Theorems.hex_96.hex_5e.Thm_GlobalTheory_T_powPullbackSec_modelUniversal_bijective
import Theorems.hex_d7.hex_43.Thm_GlobalTheory_T_universalJets_power_product
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_T_universal_statement
import Theorems.hex_8b.hex_34.Thm_GlobalTheory_ThetaField_exists_algHom_field
import Theorems.hex_f9.hex_90.Thm_GlobalTheory_ThetaFinOrd_exists_scalar
import Theorems.hex_33.hex_f1.Thm_GlobalTheory_ThetaFinOrd_finOrd_iff
import Theorems.hex_9f.hex_66.Thm_GlobalTheory_ThetaFrameLine_cst_prB
import Theorems.hex_69.hex_0f.Thm_GlobalTheory_ThetaLocalDomain_vanish_of_terms_mem
import Theorems.hex_03.hex_44.Thm_GlobalTheory_ThetaNu_isUnit_of_generates
import Theorems.hex_47.hex_ad.Thm_GlobalTheory_ThetaSectionTest_exists_nonzero_closed
import Theorems.hex_46.hex_6d.Thm_GlobalTheory_ThetaUnit_exists_eq_smul
import Theorems.hex_85.hex_ea.Thm_GlobalTheory_ThetaUnit_exists_eq_smul_group
import Theorems.hex_73.hex_71.Thm_GlobalTheory_ThetaUnit_exists_group_pt
import Theorems.hex_01.hex_7b.Thm_GlobalTheory_ThetaUnit_exists_integral_term
import Theorems.hex_3f.hex_f0.Thm_GlobalTheory_ThetaUnit_exists_mem_nonzeroLocus
import Theorems.hex_67.hex_7c.Thm_GlobalTheory_ThetaUnit_isUnit_gs_iff
import Theorems.hex_e8.hex_d9.Thm_GlobalTheory_ThetaUnit_isUnit_of_nonzeroOnSpecial
import Theorems.hex_db.hex_42.Thm_GlobalTheory_ThetaUnit_isUnit_sval
import Theorems.hex_d5.hex_49.Thm_GlobalTheory_ThetaUnit_nonzeroOnSpecial_of_mem
import Theorems.hex_f2.hex_87.Thm_GlobalTheory_ThetaUnit_secIsMul_iff
import Theorems.hex_6e.hex_51.Thm_GlobalTheory_ThetaUnit_secScal_one_iff
import Theorems.hex_ef.hex_21.Thm_GlobalTheory_TorsionImage_exists_smul_of_phiVal
import Theorems.hex_e4.hex_c1.Thm_GlobalTheory_TorsionImage_pt_eq_of_proportional
import Theorems.hex_22.hex_c0.Thm_GlobalTheory_TorsionTheta_exists_theta_acts
import Theorems.hex_47.hex_1a.Thm_GlobalTheory_TorusExt_exists_gen_val
import Theorems.hex_75.hex_00.Thm_GlobalTheory_TorusExt_exists_good_chart
import Theorems.hex_51.hex_d5.Thm_GlobalTheory_TorusExt_gt_ext_val_at
import Theorems.hex_e0.hex_63.Thm_GlobalTheory_TorusExt_val_eq_of_val_eq
import Theorems.hex_20.hex_ef.Thm_GlobalTheory_TranslMove_base_comm
import Theorems.hex_84.hex_8c.Thm_GlobalTheory_TranslMove_exists_good_pt
import Theorems.hex_aa.hex_f3.Thm_GlobalTheory_TranslMove_exists_symLift
import Theorems.hex_45.hex_e3.Thm_GlobalTheory_TranslMove_pt_pow_eq_one
import Theorems.hex_a0.hex_4d.Thm_GlobalTheory_UnboxQk_position_add
import Theorems.hex_6e.hex_2e.Thm_GlobalTheory_UnboxQk_position_val
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_UnboxQk_position_zero
import Theorems.hex_e5.hex_9c.Thm_GlobalTheory_UnboxQk_prod_th_factor
import Theorems.hex_c0.hex_cb.Thm_GlobalTheory_UnboxQk_sum_position
import Theorems.hex_47.hex_5d.Thm_GlobalTheory_UnboxQk_tau_position
import Theorems.hex_c7.hex_60.Thm_GlobalTheory_UnboxQk_xe_position_self
import Theorems.hex_7d.hex_15.Thm_GlobalTheory_UnitBallBox_box_secScal
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_VVRank_exists_isTwistPull
import Theorems.hex_5e.hex_70.Thm_GlobalTheory_VtBaseChange_isVtOver_isUUOver_baseChange
import Theorems.hex_d8.hex_fe.Thm_GlobalTheory_WeightDvd_dvd_on_group
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_7b.hex_d4.Thm_GlobalTheory_exists_boxFam_multilinear
import Theorems.hex_ca.hex_14.Thm_GlobalTheory_exists_faithfullyFlat_pushout
import Theorems.hex_80.hex_5f.Thm_GlobalTheory_exists_linearEquiv_expandsF
import Theorems.hex_9a.hex_3b.Thm_GlobalTheory_expandsAt_sub
import Theorems.hex_6b.hex_ef.Thm_GlobalTheory_expandsG_bijective_of_dvr
import Theorems.hex_1c.hex_9b.Thm_GlobalTheory_expansion_bijective_over_fields
import Theorems.hex_fb.hex_58.Thm_GlobalTheory_finOrd_box
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_fe.hex_8c.Thm_GlobalTheory_geometricallyIntegral_of_smooth_of_geometricallyConnected_fibres
import Theorems.hex_85.hex_b1.Thm_GlobalTheory_harmonic_value_of_tied_sections
import Theorems.hex_95.hex_04.Thm_GlobalTheory_thetaGrp_act_iterate_eq_of_pow_eq_one
import Theorems.hex_68.hex_59.Thm_GlobalTheory_twistBaseChange_and_valuation_statements
import Theorems.hex_43.hex_fb.Thm_P2M_GlobalTheory_BoxQk_omL_one__a4c0704d5ad7
import Theorems.hex_c6.hex_39.Thm_P2M_GlobalTheory_BoxQk_th_box__9f7f80851931
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_cf.hex_aa.Thm_P2M_GlobalTheory_FieldBaseChange_sval_smul__9bcebbd1d3c5
import Theorems.hex_07.hex_f5.Thm_P2M_GlobalTheory_FieldBaseChange_sval_zero__c17798940263
import Theorems.hex_d2.hex_d1.Thm_P2M_GlobalTheory_GeneratorFrame_gs_appLE__126f9094b09f
import Theorems.hex_c4.hex_2e.Thm_P2M_GlobalTheory_IndivisibleSection_cst_mul__48f436d796ba
import Theorems.hex_e9.hex_54.Thm_P2M_GlobalTheory_IndivisibleSection_cst_one__21ea7f0379b8
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_9e.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_of_sval
import Theorems.hex_d9.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_fam_eq_zero
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_2e.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isBoxFamB_boxFamB
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_f0.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiFun_of
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_49.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_sub
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_09.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gt
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_52.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_gt
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_31.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cubAt
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_06.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_vtUniq_obj
import Theorems.hex_9b.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_H1_ClosedPointWeilPower_gen_local_linComb
import Theorems.hex_13.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_finOrdExists_of
import Theorems.hex_c3.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_H1_phiPow_of
import Theorems.hex_68.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_H1_weil_move
import Theorems.hex_82.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_weightIndep
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj IsLocalRing NumberField
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
theorem tateTransport_holds (hW : WeilSt) : TateTransportStatement := by
  intro E _ _ _ H R _ _ I t P F _ _ Dw
  letI := H.starRing
  intro I₀
  have := P.U.gen_hom
  have gpG : IsGrpPullback P.A.A t.G (jK R) (P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK R)) := by
    have : IsMonHom P.U.gen.symm.hom := by show IsMonHom P.U.gen.inv; infer_instance
    exact ((isGrpPullback_of_iso P.U.gen.symm).comp (isGrpPullback_pullback t.G (jK R))).congr (Category.id_comp _) rfl
  have hgi : P.U.gen.inv.left ≫ P.U.gen.hom.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  have hext : LBIso (P.A.L.pull P.U.gen.hom.left) (t.PP.L.pull (pullback.fst t.G.hom (jK R))) := by
    have h := P.U.ext
    rw [P.bundle] at h
    exact h
  have hL : LBIso P.A.L (t.PP.L.pull (P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK R))) := by
    have h1 : LBIso (P.A.L.pull (P.U.gen.inv.left ≫ P.U.gen.hom.left))
        (t.PP.L.pull (P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK R))) :=
      LBIso.chartPull (chartPullSame P.A.L _ (fun _ => P.U.gen.hom.left) _ P.U.gen.inv.left fun _ => rfl)
        (chartPullSame t.PP.L _ (fun _ => pullback.fst t.G.hom (jK R)) _ P.U.gen.inv.left fun _ => rfl) hext
    exact LBIso.chartPull (chartPullUnpull P.A.L _ hgi)
      (chartPullSame t.PP.L _ _ _ (𝟙 _) fun _ => (Category.id_comp _).symm) h1
  obtain ⟨w, hw⟩ := hL
  let Φ := pushHom gpG (TFK (R := R) F)
  have hinj : Function.Injective Φ := fun x y hxy =>
    Over.OverMorphism.ext (gpG.1.hom_ext (congrArg CommaMorphism.left hxy) (by rw [Over.w x, Over.w y]))
  have hsurj : Function.Surjective Φ := fun x₀ =>
    ⟨Over.homMk (gpG.1.lift x₀.left (jFK (R := R) F) (Over.w x₀)) (gpG.1.lift_snd _ _ _),
      Over.OverMorphism.ext (gpG.1.lift_fst _ _ _)⟩
  let Φe : (TFK (R := R) F ⟶ P.A.A) ≃* (TF (R := R) F ⟶ t.G) := MulEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  have hΦ : ∀ x, Φe x = pushPt gpG.1.w x := fun x => rfl
  have actA : ∀ a, (P.oA.act a).left ≫ P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK R) =
      P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK R) ≫ (t.act.act a).left := by
    intro a
    have e : P.oA.act a ≫ P.U.gen.inv = P.U.gen.inv ≫ (Over.pullback (jK R)).map (t.act.act a) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact ((Iso.inv_comp_eq _).2 (P.lin.ext a)).symm
    rw [← Category.assoc, ← Over.comp_left, e, Over.comp_left, Category.assoc]
    exact congrArg _ (pullback.lift_fst _ _ _)
  have hact : ∀ x a, Φe (x ≫ P.oA.act a) = Φe x ≫ t.act.act a := fun x a => by
    apply Over.OverMorphism.ext
    show (x ≫ P.oA.act a).left ≫ _ = (pushPt gpG.1.w x).left ≫ (t.act.act a).left
    rw [Over.comp_left, Category.assoc, actA]; rfl
  have hpow : ∀ n, 0 < n → ∀ a, (Φe.symm (I₀.ev n a)) ^ n = 1 := fun n hn a => by
    rw [← map_pow, (I₀.onto n hn _).2 ⟨a, rfl⟩, map_one]
  refine ⟨
    { ζ := I₀.ζ
      ζ_prim := I₀.ζ_prim
      ζ_pow := I₀.ζ_pow
      ev := fun n a => Φe.symm (I₀.ev n a)
      add := fun n a b => by simp only [I₀.add, map_mul]
      lin := fun n c a => by
        show Φe.symm (I₀.ev n (c • a)) = Φe.symm (I₀.ev n a) ≫ P.oA.act c
        apply Φe.injective
        rw [MulEquiv.apply_symm_apply, hact, MulEquiv.apply_symm_apply]
        exact I₀.lin n c a
      ker := fun n hn a => (map_eq_one_iff _ Φe.symm.injective).trans (I₀.ker n hn a)
      onto := fun n hn x => by
        rw [← map_eq_one_iff Φe Φe.injective, map_pow, I₀.onto n hn]
        exact exists_congr fun a => Φe.symm_apply_eq.symm
      tower := fun n m hn hm a => by rw [← map_pow, I₀.tower n m hn hm a]
      isom := fun n hn a b => by
        have h := I₀.isom n hn a b
        rw [← Φe.apply_symm_apply (I₀.ev n a), ← Φe.apply_symm_apply (I₀.ev n b), hΦ, hΦ] at h
        exact weil_move hW P F gpG w hw n _ _ (hpow n hn a) (hpow n hn b) _ h }, fun n => rfl⟩
end ReciprocityTheory.ChartRestriction.G.H1
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open IsDedekindDomain
namespace GlobalTheory.IntegralTate
theorem nonempty_tateIso_of_intChart : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l),
 letI := H.starRing
 ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y) (P : PELUnif (maximalIdeal T.V) C.I.G) (F : Type) [Field F] [IsAlgClosed F] [CharZero F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F], Nonempty (TateIso Dw F (TFK (R := T.V) F ⟶ P.A.A) (fun a x => x ≫ P.oA.act a) (fun k x x' z => WeilIs P.A.A P.A.L k x x' (unitOn z))) := by
  intro E _ _ _ H Dw l Xo c
  letI := H.starRing
  intro T io y C P F _ _ _ _ _ _
  letI := io.toAlgebra
  obtain ⟨β, hβ⟩ := GlobalTheory.LevelFibre.exists_spMap ((jFK (R := T.V) F ≫ y.1.x) ≫ Xo.s)
  obtain ⟨-, I₀, -⟩ := Xo.univ.geom F (jFK (R := T.V) F ≫ y.1.x) β hβ
  obtain ⟨I₁⟩ := nonempty_tateIso_pull C.I.m1 (jFK (R := T.V) F) I₀
  obtain ⟨I₂, -⟩ := GlobalTheory.LevelFibre.exists_tate_push_comm C.I.m2 (jFK (R := T.V) F) _ rfl
    (ObjPull.pushEquiv C.I.m2.cart (Over.mk (jFK (R := T.V) F))) (fun _ => rfl) I₁
  obtain ⟨I₃, -⟩ := ReciprocityTheory.ChartRestriction.G.H1.tateTransport_holds GlobalTheory.firstFiveLaws.1.weil E H T.V _ C.I.G P F Dw I₂
  exact ⟨I₃⟩
end GlobalTheory.IntegralTate
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open IsDedekindDomain
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.nonempty_tateIsometry_integralFramedPoint_chart : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l),
 letI := H.starRing
 ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y) (P : PELUnif (maximalIdeal T.V) C.I.G) (F : Type) [Field F] [IsAlgClosed F] [CharZero F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F], Nonempty (TateIso Dw F (TFK (R := T.V) F ⟶ P.A.A) (fun a x => x ≫ P.oA.act a) (fun k x x' z => WeilIs P.A.A P.A.L k x x' (unitOn z))) := by
  first | exact @GlobalTheory.IntegralTate.nonempty_tateIso_of_intChart | exact GlobalTheory.IntegralTate.nonempty_tateIso_of_intChart | (intros; apply GlobalTheory.IntegralTate.nonempty_tateIso_of_intChart <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.AlphaForm
theorem alphaForm_at_point : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (nab : NabV Xo c), IsNab Xo c nab → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra c.F F] (yF : FrPt Xo c F) (α : 𝓞 E), α * star α = (l.M : 𝓞 E) → l.Mb = Ideal.span {star α} → ∀ (n : ℕ) (b : Fin n → (ptO Xo yF.x ⟶ Xo.univ.t.G)) (hh : Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (l.M : ℤ) (ptO Xo yF.x))), (∀ i, b i ≫ Xo.univ.t.act.act (star α) = 1) → (∀ i, IsTransPull Xo.univ.t.G Xo.univ.t.PP (Xo.univ.t.act.act α) l.M yF.s (b i) (hh i)) → ∃ (xx : Fin n → Dw.La) (Fs : Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((l.M : ℤ) ^ 2) (ptO Xo yF.x))), (∀ i, IsVtOver Xo.univ.t.G Xo.univ.t.PP l.M (KilledBy Xo (l.Mb ^ 2)) yF.s (levPt Xo yF.x (xx i)) (Fs i)) ∧ ∀ (a : ((E →+* ℂ) × ℕ → ℕ)) (Pp : MvPolynomial (LtN Dw n) c.F), Pp ∈ harmA c a n → ∑ m ∈ Pp.support, algebraMap c.F F (Pp.coeff m) * ∏ i, nab yF (l.M : ℤ) (hh i) (colOf m i) = algebraMap c.F F (nrm Dw c a α) * thExpr Xo c nab yF Pp Fs := by
  intro E _ _ _ H Dw l Xo c nab hnab F _ _ _ yF α hα hMb n b hh hb hT
  letI := H.starRing
  have hI := fun i => GlobalTheory.T.normalizedPullback_conjugate_translate_eq_translate_level E H Dw l Xo c F yF.x α hα hMb yF.s (b i) (hh i) (hb i) (hT i)
  choose Fs hN hV using hI
  have hK : ∀ i, KilledBy Xo l.Mb (b i ≫ Xo.univ.t.act.act α) := by
    intro i
    unfold KilledBy
    intro x hx
    rw [hMb, Ideal.mem_span_singleton'] at hx
    obtain ⟨r, rfl⟩ := hx
    have e : α * (r * star α) = star α * (α * r) := by ring
    rw [Category.assoc, ← Xo.univ.t.act.mul, e, Xo.univ.t.act.mul, ← Category.assoc, hb i]
    haveI := Xo.univ.t.act.hom (α * r)
    simp
  choose xx hxx using fun i => GlobalTheory.T.exists_levelPoint_eq_of_killedByHalfLevel E H Dw l Xo c F yF (b i ≫ Xo.univ.t.act.act α) (hK i)
  refine ⟨xx, Fs, fun i => by rw [hxx i]; exact hV i, ?_⟩
  intro a Pp hPp
  have hs : star α * star (star α) = ((l.M : ℕ) : 𝓞 E) := by rw [star_star, _root_.mul_comm]; exact hα
  have hz : ((l.M : ℤ) ^ 2) = ((l.M * l.M : ℕ) : ℤ) := by push_cast; ring
  have h := GlobalTheory.T.harmonic_value_normalised_pullback_chain_rule E H Dw l Xo c nab hnab F yF (star α) l.M l.M ((l.M : ℤ) ^ 2) hs hz n hh Fs hN a Pp hPp
  have hM : ((l.M : ℕ) : c.F) ≠ 0 := Nat.cast_ne_zero.2 (by have := l.three_le; omega)
  unfold thExpr
  rw [h]
  by_cases h0 : Pp = 0
  · subst h0
    simp
  have key : nrm Dw c a α * ((l.M : c.F) ^ Pp.totalDegree)⁻¹ * nrm Dw c a (star α) = 1 := by
    rw [totalDegree_harm c hPp h0, _root_.mul_right_comm, nrm_mul_nrm Dw c a α (star α) l.M hα]
    exact mul_inv_cancel₀ (pow_ne_zero _ hM)
  rw [← _root_.mul_assoc, ← _root_.mul_assoc, ← map_mul, ← map_mul, key, map_one, _root_.one_mul]
end GlobalTheory.AlphaForm
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.IntegralBox
open GlobalTheory.BoxIndep GlobalTheory.FieldBaseChange
variable {X Y Z : Scheme.{0}}
theorem box_indep {V : Type} [CommRing V] [IsDomain V] {F : Type} [Field F] (φ : V →+* F) {j : ℕ}
    {D D' : DegPre V} (pD : IsPowDeg D' D j) {k m : ℕ} (b : ∀ α, Fin m → SecMod D k α)
    (hb : ∀ α (c : Fin m → F), ∑ i, c i • pullBC φ D k α (b α i) = 0 → c = 0) (α' : D'.X)
    (c : (Fin j → Fin m) → F)
    (hc : ∑ a, c a • pullBC φ D' k α' (boxFamB pD k (fun i α => b α (a i)) α') = 0) : c = 0 := by
  let T₀ : Over (Spec (CommRingCat.of V)) := Over.mk (spMap φ)
  have := D.P.isAb.smooth
  have := D.P.isAb.geomConnected
  have hg := geometricallyIntegral_of_smooth_of_geometricallyConnected_fibres D.P.A.hom
  have hint : IsIntegral (T₀ ⊗ D.P.A).left := hg.geometrically_isIntegral _ _ _ (isPullback_snd φ D)
  choose J₀ hJ₀ using fun χ : (T₀ ⊗ D.P.A).left ⟶ D.P.A.left =>
    exists_chart D.P.isLB (χ (genericPoint (T₀ ⊗ D.P.A).left))
  have hJ₀ : Good D.P.L _ J₀ := hJ₀
  obtain ⟨Z, q, r, hq, hr, H⟩ := exists_test (F := F) (fst T₀ D.P.A).left _
    (fun i => hJ₀.mem (fun a => (snd T₀ D.P.A).left ≫ D.famφB (pD.xe α' i) a) (𝟙 _))
    (fun i l => (pullBC φ D k (pD.xe α' i) (b _ l)).f _)
    (fun i c hc => hb _ c (eq_zero_of_generic _ _ hJ₀ ((sval_comb _ c _ (𝟙 _) hJ₀).trans (by
      rw [Category.id_comp]; exact hc))))
  let T : Over (Spec (CommRingCat.of V)) := Over.mk (q ≫ T₀.hom)
  let q' : T ⟶ T₀ := Over.homMk q rfl
  let r' : Fin j → (T ⟶ T₀ ⊗ D.P.A) := fun i => Over.homMk (r i) (by
    rw [← Over.w (fst T₀ D.P.A), ← Category.assoc, hq]; rfl)
  let ρ : T ⟶ T₀ ⊗ D'.P.A := lift q' (Fan.IsLimit.lift pD.pw.lim fun i => r' i ≫ snd _ _)
  have hρ : ∀ i, (ρ ≫ snd _ _) ≫ pD.pw.pr i = r' i ≫ snd _ _ := fun i => by
    rw [lift_snd]
    exact Fan.IsLimit.fac pD.pw.lim _ i
  have hρ' : ∀ i, ((ρ.left : Z ⟶ _) ≫ (snd T₀ D'.P.A).left) ≫ (pD.pw.pr i).left =
      r i ≫ (snd T₀ D.P.A).left := fun i => congrArg (fun g => g.left) (hρ i)
  have hρq : (ρ.left : Z ⟶ _) ≫ (fst T₀ D'.P.A).left = q :=
    congrArg (fun g => g.left) (lift_fst q' (Fan.IsLimit.lift pD.pw.lim fun i => r' i ≫ snd _ _))
  refine H c fun z => ?_
  choose J hJ using fun ψ : Z ⟶ D.P.A.left => exists_chart D.P.isLB (ψ z)
  have hJ : Good D.P.L z J := hJ
  choose J' hJ' using fun ψ : Z ⟶ D'.P.A.left => exists_chart D'.P.isLB (ψ z)
  have hJ' : Good D'.P.L z J' := hJ'
  have E := (sval_comb _ c _ (ρ.left : Z ⟶ _) hJ').symm.trans
    ((congrArg (fun s : SecModBC φ D' k α' => sval (Z := Z) s ρ.left z J') hc).trans (sval_zero' hJ' _))
  rw [hρq] at E
  obtain ⟨u, hu⟩ : ∃ u : Z.presheaf.stalk z, ∀ a : Fin j → Fin m,
      u * sval (Z := Z) (pullBC φ D' k α' (boxFamB pD k (fun i α => b α (a i)) α')) ρ.left z J' =
      ∏ i, sval (pullBC φ D k (pD.xe α' i) (b _ (a i))) (r i) z J := by
    refine ⟨(∏ a, bw pD.w (((ρ.left : Z ⟶ _) ≫ (snd T₀ D'.P.A).left) ≫ D'.famφB α' a) z
      (fun i => J ((((ρ.left : Z ⟶ _) ≫ (snd T₀ D'.P.A).left) ≫ D'.famφB α' a) ≫ (pD.pw.pr i).left))
      (J' (((ρ.left : Z ⟶ _) ≫ (snd T₀ D'.P.A).left) ≫ D'.famφB α' a)) ^ DegPre.famε k a).val, fun a => ?_⟩
    obtain ⟨hψ, H'⟩ := isBoxFamB_boxFamB pD k (fun i α => b α (a i)) α'
    refine (congrArg _ (sval_pullBC φ D' _ _ hJ')).trans ((BoxFamScalar.box_sval pD.w hψ _ _ _ H' _ z hJ hJ').trans
      (Finset.prod_congr rfl fun i _ => ?_))
    rw [sval_pullBC φ D _ _ hJ]
    exact congrArg (fun g => sval (b _ (a i)) g z J) (hρ' i)
  obtain ⟨v, hv⟩ : ∃ v : Fin j → Z.presheaf.stalk z, ∀ i l,
      gs (r i) z (LB.wchart D.P.L (fun a => (snd T₀ D.P.A).left ≫ D.famφB (pD.xe α' i) a)
          (fun a => J₀ (𝟙 _ ≫ (snd T₀ D.P.A).left ≫ D.famφB (pD.xe α' i) a)))
        ((pullBC φ D k (pD.xe α' i) (b _ l)).f
          (fun a => J₀ (𝟙 _ ≫ (snd T₀ D.P.A).left ≫ D.famφB (pD.xe α' i) a))) =
      v i * sval (pullBC φ D k (pD.xe α' i) (b _ l)) (r i) z J :=
    ⟨_, fun i l => sec_trans _ (r i) z (hr i z) (hJ.mem _ (r i))⟩
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) ((Finset.mul_sum _ _ ((∏ i, v i) * u)).symm.trans
    ((congrArg _ E).trans (mul_zero _)))
  refine Eq.trans (congrArg _ (((Finset.prod_congr rfl fun i _ => hv i (a i)).trans Finset.prod_mul_distrib).trans
    (congrArg _ (hu a).symm))) ?_
  exact (congrArg _ (_root_.mul_assoc _ _ _).symm).trans (mul_left_comm _ _ _)
end GlobalTheory.IntegralBox
end
section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.BoxFrame
open GlobalTheory.IntegralBox
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
theorem main : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] (ϖ : V), Irreducible ϖ → ∀ (n : ℕ) (D D' : DegData V (maximalIdeal V)) (pD : IsPowDeg D'.toPre D.toPre n) (F : Type) [Field F] [Algebra (FractionRing V) F] (θ : Fam D.toPre F 1) (Θ : Fam D'.toPre F 1), ThFrame D ϖ F θ → IsBoxFam pD F 1 Θ (fun _ => θ) → ThFrame D' ϖ F Θ := by
  intro V _ _ _ _ ϖ hϖ n D D' pD F _ _ θ Θ ⟨σ, σF, hs, he, hn⟩ hB
  have hT := GlobalTheory.twistBaseChange_and_valuation_statements.1
  have hex : ∀ α : D.toPre.X, ∃ s : SecMod D.toPre 1 α, pullBC (residue V) D.toPre 1 α s ≠ 0 ∧
      (α = 0 → GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε 1) (θ.s α)
        (D.toPre.famφB α) (DegPre.famε 1) s (DegPre.prB D.toPre F).left 1) := fun α => by
    by_cases hα : α = 0
    · subst hα
      refine ⟨σ, fun h => ?_, fun _ => ?_⟩
      · obtain ⟨τ, hτ⟩ := dvd_of_pull_eq_zero hT hϖ D.toPre le_rfl σ h
        exact hn ⟨τ, (dvd_iff D.toPre ϖ σ τ).2 hτ⟩
      · rw [show θ.s 0 = σF from SecOps.sec_ext he]
        exact hs
    · obtain ⟨s, hs⟩ := exists_pull_ne_zero hT D.toPre α
      exact ⟨s, hs, fun h => absurd h hα⟩
  choose f hf hf' using hex
  refine ⟨boxFamB pD 1 (fun _ α => f α) 0, Θ.s 0,
    UnitBallBox.box_secScal pD hB (isBoxFamB_boxFamB pD 1 _) 0
      (fun i => hf' _ (by rw [map_zero]; rfl)), fun _ => rfl, ?_⟩
  rintro ⟨τ, hτ⟩
  have h1 := (dvd_iff D'.toPre ϖ _ τ).1 hτ
  have h2 : residue V ϖ = 0 := (residue_eq_zero_iff _).2 (by
    rw [hϖ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self ϖ)
  have h3 : pullBC (residue V) D'.toPre 1 0 (boxFamB pD 1 (fun _ α => f α) 0) = 0 := by
    exact (congrArg _ h1).trans ((map_smulₛₗ (pullBC (residue V) D'.toPre 1 0) ϖ τ).trans (by rw [h2, zero_smul]))
  have h4 := box_indep (residue V) pD (m := 1) (fun α _ => f α) (fun α c hc => by
    rw [Fin.sum_univ_one, smul_eq_zero] at hc
    funext i
    rw [Subsingleton.elim i 0]
    exact hc.resolve_right (hf α)) 0 (fun _ => 1) (Finset.sum_eq_zero fun a _ => (congrArg _ h3).trans (smul_zero _))
  exact one_ne_zero (congrFun h4 fun _ => 0)
end GlobalTheory.BoxFrame
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.ThetaFrameLine
theorem main : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] (ϖ : V), Irreducible ϖ → ∀ (D : DegData V (maximalIdeal V)) (F : Type) [Field F] [Algebra (FractionRing V) F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ θ θ' : Fam D.toPre F 1, ThFrame D ϖ F θ → ThFrame D ϖ F θ' → ∃ u : F, v u = 0 ∧ Fam.IsSmul D.toPre F u θ θ' := by
  intro V _ _ _ _ ϖ hϖ D F _ _ v hv θ θ' h h'
  obtain ⟨σ, σF, hs, he, hn⟩ := h
  obtain ⟨τ, τF, ht, hf, hm⟩ := h'
  have hL := D.toPre.P.isLB
  have gσ := GlobalTheory.IndivisibleSection.secBGenerates_of_not_dvd GlobalTheory.firstFiveLaws.1.secBaseChange V ϖ hϖ D σ hn
  obtain ⟨a, ha, -⟩ := gσ τ
  have hu : IsUnit a := by
    by_contra hna
    have hmem : a ∈ maximalIdeal V := hna
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.mem_span_singleton] at hmem
    obtain ⟨b, rfl⟩ := hmem
    refine hm ⟨SecOps.secScale (Out.scal D.toPre.P.A.hom b) σ, ?_⟩
    show SecIsMul D.toPre.P.A.hom ϖ τ (SecOps.secScale (Out.scal D.toPre.P.A.hom b) σ)
    intro j
    refine (ha j).trans ?_
    simp only [SecOps.secScale, Out.scal, resTop, map_mul, _root_.mul_assoc]
  refine ⟨algebraMap (FractionRing V) F (algebraMap V (FractionRing V) a), ?_, ?_⟩
  · have := hv (algebraMap V (FractionRing V) a) 0 ⟨hu.unit, by simp⟩
    simpa using this
  · set u := algebraMap (FractionRing V) F (algebraMap V (FractionRing V) a) with hudef
    have eθ : θ.s 0 = σF := SecOps.sec_ext he
    have eθ' : θ'.s 0 = τF := SecOps.sec_ext hf
    have h0 : ∀ j, (θ'.s 0).f j = ((u • θ).s 0).f j := by
      refine sec_ext_val hL fun y J hJ => ?_
      have e₁ := GlobalTheory.PullIntegral.sval_of_secScal hs (𝟙 _) y hJ
      have e₂ := GlobalTheory.PullIntegral.sval_of_secScal ht (𝟙 _) y hJ
      have e₃ := GlobalTheory.IndivisibleSection.sval_of_secIsMul ha (𝟙 _ ≫ (DegPre.prB D.toPre F).left) y hJ
      have o : gs (𝟙 (DegPre.BF D.toPre F).left) y ⊤ 1 = 1 := by
        rw [gs_eq _ y ⊤ trivial, map_one, map_one]
      rw [o, _root_.one_mul] at e₁ e₂
      rw [e₁, e₂, cst_prB, ← eθ, ← eθ'] at e₃
      refine e₃.trans ?_
      have hmem := hJ.mem (DegPre.famφ D.toPre F 0) (𝟙 _)
      exact ((gs_mul (𝟙 _) y _ hmem _ _).trans (congrArg₂ (· * ·) (gs_res (𝟙 _) y le_top hmem _) rfl)).symm
    refine (isSmul_iff u θ θ').2 (sub_eq_zero.1 (fam_ext fun α j => TG.fam_eq_zero hϖ (θ' - u • θ) (fun j => ?_) α j))
    exact (congrArg (· + -((u • θ).s 0).f j) (h0 j)).trans (add_neg_cancel _)
end GlobalTheory.ThetaFrameLine
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.thetaFrameFamilies_differ_by_valuationZero_unit : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] (ϖ : V), Irreducible ϖ → ∀ (D : DegData V (maximalIdeal V)) (F : Type) [Field F] [Algebra (FractionRing V) F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ θ θ' : Fam D.toPre F 1, ThFrame D ϖ F θ → ThFrame D ϖ F θ' → ∃ u : F, v u = 0 ∧ Fam.IsSmul D.toPre F u θ θ' := by
  first | exact @GlobalTheory.ThetaFrameLine.main | exact GlobalTheory.ThetaFrameLine.main | (intros; apply GlobalTheory.ThetaFrameLine.main <;> assumption)
end
section
noncomputable section
namespace GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
section Values
variable {X Y Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
end Values
end GlobalTheory.TorusExt
end
end
section
noncomputable section
namespace GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
end GlobalTheory.TorusExt
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.UnboxQk
open GlobalTheory.BoxFamily GlobalTheory.BoxQk GlobalTheory.TorusExt
section Deg
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
theorem exists_gt_at {y : (TF (R := R) F).left} {J} (hJ : Good D.P.L y J) (b : TF (R := R) F ⟶ D.P.A)
    (f : D.X → ((TF (R := R) F).left.presheaf.stalk y)ˣ) (f₀ : f 0 = 1)
    (hf : ∀ χ χ', f (χ + χ') * th D y J (cP D _ χ) (cP D _ χ') b = f χ * f χ') :
    ∃ g : GtPtF D F, g.b = b ∧ ∀ χ, charVal g χ y J = f χ := by
  choose v hv vv using fun χ => exists_gen_val (F := F) D.P.isLB (DegPre.gtφ D F b χ) DegPre.gtε hJ (f χ)
  refine (exists_gt b v hv (fun _ _ _ _ => rfl) (fun y' J' hJ' => ?_) (fun χ χ' y' J' hJ' => ?_)).imp
    fun _ h => ⟨h.1, fun χ => (h.2 χ y J hJ).trans (vv χ)⟩
  · obtain rfl := pt_eq y y'
    refine (val_eq_of_val_eq (φ' := PEmpty.elim) (ε' := PEmpty.elim) (fun U _ h => ?_) (hv 0) oneGen_isGen hJ hJ'
      ((vv 0).trans (f₀.trans (val_one _).symm))).trans (val_one _)
    rw [prod_gt, cPoint_zero, _root_.one_mul]; simp
  · obtain rfl := pt_eq y y'
    refine ((val_mul hJ' _ _ _).trans (congrArg₂ (· * ·) rfl (val_cubAt hJ' _ _ _))).symm.trans
      (Eq.trans (val_eq_of_val_eq (fun U _ h => ?_) (mulGen_isGen _ _ _ _ _ _ _ (hv _) (cubAt_isGen _ _ _))
        (mulGen_isGen _ _ _ _ _ _ _ (hv χ) (hv χ')) hJ hJ'
        (((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (vv _) (val_cubAt hJ _ _ _))).trans ((hf χ χ').trans
          ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (vv _) (vv _))).symm))) (val_mul hJ' _ _ _))
    refine (prod_sum₂ (K := Fin 4) (K' := thK) (U := U) _ (prod_gt b (χ + χ') h)
      (prod_cub (cP D _ χ) (cP D _ χ') b h)).trans
      (Eq.trans ?_ (prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := U) _ (prod_gt b χ h) (prod_gt b χ' h)).symm)
    rw [cPoint_add]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
end Deg
end GlobalTheory.UnboxQk
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.UnboxQk
open GlobalTheory.BoxFamily GlobalTheory.BoxQk GlobalTheory.TorusExt
section Deg
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
section Values
variable {y : (TF (R := R) F).left} {J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι}
  {J' : ((TF (R := R) F).left ⟶ D'.P.A.left) → D'.P.L.ι} (hJ : Good D.P.L y J) (hJ' : Good D'.P.L y J')
include hJ
include hJ'
theorem exists_comp (hG : GlobalFnsSt) (g' : GtPtF D' F) (i : Fin j) :
    ∃ g : GtPtF D F, g.b = g'.b ≫ pD.pw.pr i ∧ ∀ χ, charVal g χ y J =
      omL pD y J J' (cP D' _ (intersection_update_fsHerm_neg_one pD i χ)) g'.b * charVal g' (intersection_update_fsHerm_neg_one pD i χ) y J' := by
  refine exists_gt_at hJ _ _ ?_ fun χ χ' => ?_
  · rw [position_zero, cPoint_zero, omL_one', charVal_zero g' hJ', _root_.one_mul]
  · have e := th_box pD hJ hJ' hG (cP D' _ (intersection_update_fsHerm_neg_one pD i χ)) (cP D' _ (intersection_update_fsHerm_neg_one pD i χ')) g'.b
    rw [prod_th_factor pD hJ, cPoint_pr, xe_position_self, ← cPoint_add, ← position_add] at e
    have e₂ := charVal_add g' hJ' (intersection_update_fsHerm_neg_one pD i χ) (intersection_update_fsHerm_neg_one pD i χ')
    rw [← position_add] at e₂
    have a₁ := congrArg Additive.ofMul e
    have a₂ := congrArg Additive.ofMul e₂
    apply Additive.ofMul.injective
    simp only [ofMul_mul] at a₁ a₂ ⊢
    linear_combination (norm := abel) a₂ - a₁
end Values
end Deg
end GlobalTheory.UnboxQk
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.UnboxQk
open GlobalTheory.BoxFamily GlobalTheory.BoxQk GlobalTheory.TorusExt
section Deg
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
theorem exists_unboxGt (hG : GlobalFnsSt) (g' : GtPtF D' F) : ∃ g : Fin j → GtPtF D F, IsBoxGtF pD F g' g := by
  obtain ⟨y, J, hJ⟩ := exists_good_chart D F
  obtain ⟨J', hJ'⟩ := exists_good_at D'.P.isLB y
  choose g hb hv using exists_comp pD hJ hJ' hG g'
  obtain ⟨g'', h⟩ := exists_boxGt pD hG g
  have eb : g''.b = g'.b := pt_ext pD fun i => (h.1 i).trans (hb i)
  have add : ∀ a b, charVal g'' a y J' = charVal g' a y J' → charVal g'' b y J' = charVal g' b y J' →
      charVal g'' (a + b) y J' = charVal g' (a + b) y J' := fun a b ha hb => by
    have e₁ := charVal_add g'' hJ' a b
    rw [eb, ha, hb, ← charVal_add g' hJ' a b] at e₁
    exact mul_right_cancel e₁
  have all : ∀ x, charVal g'' x y J' = charVal g' x y J' := fun x => by
    rw [← sum_position pD x]
    refine Finset.sum_induction _ (fun x => charVal g'' x y J' = charVal g' x y J') add
      ((charVal_zero g'' hJ').trans (charVal_zero g' hJ').symm) fun i _ => ?_
    have e := (position_val pD hJ hJ' h i (pD.xe x i)).trans (hv i _)
    rw [eb] at e
    exact mul_left_cancel e
  obtain rfl : g'' = g' := gt_ext_val_at eb hJ' all
  exact ⟨g, h⟩
end Deg
end GlobalTheory.UnboxQk
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.UnboxQk
open GlobalTheory.BoxFamily GlobalTheory.BoxQk GlobalTheory.TorusExt
section Deg
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
theorem unbox_isAdd (hG : GlobalFnsSt) {g₁' g₂' g₃' : GtPtF D' F} {g₁ g₂ g₃ : Fin j → GtPtF D F}
    (h₁ : IsBoxGtF pD F g₁' g₁) (h₂ : IsBoxGtF pD F g₂' g₂) (h₃ : IsBoxGtF pD F g₃' g₃)
    (ha : g₁'.IsAdd g₂' g₃') (i : Fin j) : (g₁ i).IsAdd (g₂ i) (g₃ i) := by
  haveI := pD.pw.hom i
  obtain ⟨b, v⟩ := (isAdd_iff_val _ _ _).1 ha
  refine (isAdd_iff_val _ _ _).2 ⟨by rw [← h₃.1, ← h₁.1, ← h₂.1, b, MonObj.mul_comp], fun χ y J hJ => ?_⟩
  obtain ⟨J', hJ'⟩ := exists_good_at D'.P.isLB y
  have e := th_box' pD hJ hJ' hG (cP D' _ (intersection_update_fsHerm_neg_one pD i χ)) g₁'.b g₂'.b
  rw [prod_th_factor pD hJ, ← b, h₁.1, h₂.1] at e
  rw [← position_val pD hJ hJ' h₁, ← position_val pD hJ hJ' h₂, ← position_val pD hJ hJ' h₃]
  have a₁ := congrArg Additive.ofMul e
  have a₂ := congrArg Additive.ofMul (v (intersection_update_fsHerm_neg_one pD i χ) y J' hJ')
  apply Additive.ofMul.injective
  simp only [ofMul_mul] at a₁ a₂ ⊢
  linear_combination (norm := abel) a₂ - a₁
end Deg
end GlobalTheory.UnboxQk
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.UnboxQk
open GlobalTheory.BoxFamily GlobalTheory.BoxQk GlobalTheory.TorusExt
section Deg
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
theorem unbox_isIota (hB : D.TauBimult) {g' : GtPtF D' F} {g : Fin j → GtPtF D F} (h : IsBoxGtF pD F g' g)
    {x : D'.X} (hι : GtPtF.IsIota x g') (i : Fin j) : GtPtF.IsIota (pD.xe x i) (g i) := by
  obtain ⟨b, v⟩ := (isIota_iff_val _ _).1 hι
  refine (isIota_iff_val _ _).2 ⟨by rw [← h.1, b, cPoint_pr], fun χ y J hJ => ?_⟩
  obtain ⟨J', hJ'⟩ := exists_good_at D'.P.isLB y
  rw [← position_val pD hJ hJ' h, v _ y J' hJ', b]
  exact tau_position pD hJ hJ' hB i χ x
end Deg
end GlobalTheory.UnboxQk
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.UnboxQk
open GlobalTheory.BoxFamily GlobalTheory.BoxQk GlobalTheory.TorusExt
section Deg
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
theorem unbox_isZero {g' : GtPtF D' F} {g : Fin j → GtPtF D F} (h : IsBoxGtF pD F g' g) (hz : g'.IsZero)
    (i : Fin j) : (g i).IsZero := by
  haveI := pD.pw.hom i
  obtain ⟨b, v⟩ := (isZero_iff_val _).1 hz
  refine (isZero_iff_val _).2 ⟨by rw [← h.1, b, MonObj.one_comp], fun χ y J hJ => ?_⟩
  obtain ⟨J', hJ'⟩ := exists_good_at D'.P.isLB y
  rw [← position_val pD hJ hJ' h, v _ y J' hJ', b, omL_one, _root_.mul_one]
end Deg
end GlobalTheory.UnboxQk
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.UnboxQk
open GlobalTheory.BoxFamily GlobalTheory.BoxQk GlobalTheory.TorusExt
section Deg
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
theorem exists_unbox (hG : GlobalFnsSt) (hB : D.TauBimult) {k : ℕ} (p' : QkPt D' F k) :
    ∃ p : Fin j → QkPt D F k, IsBoxQk pD F k p' p := by
  choose ub hub using fun g' : GtPtF D' F => exists_unboxGt pD hG g'
  obtain ⟨h, ⟨gs, g₀, gst, gl⟩, hι⟩ := p'.eq
  exact ⟨fun i => ⟨pD.xe p'.y i, ub p'.g i, ub h i,
    ⟨fun n => ub (gs n) i, unbox_isZero pD (hub _) g₀ i,
      fun n => unbox_isAdd pD hG (hub _) (hub _) (hub _) (gst n) i, congrArg (fun g => ub g i) gl⟩,
    unbox_isIota pD hB (hub _) hι i⟩, rfl, hub _⟩
end Deg
end GlobalTheory.UnboxQk
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.UnboxQk
open GlobalTheory.BoxFamily GlobalTheory.BoxQk GlobalTheory.TorusExt
open FieldBaseChange TorsionImage
theorem image_unique (hL : Laws) {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    [IsCommMonObj G] (U : Unif I D A G) (F : Type) [Field F] [Algebra (FractionRing R) F] (n : ℕ) (hn : 1 ≤ n)
    (p : QkPt D.toPre F n) (x x' : TFK (R := R) F ⟶ A.A) (hx : QkToAkU U.toUnifPre F n p x)
    (hx' : QkToAkU U.toUnifPre F n p x') : x = x' := by
  obtain ⟨w₀, hw₀⟩ := U.ext
  obtain ⟨θ, rfl, -⟩ := TorsionTheta.exists_theta_acts hL.kerPow _ A F _ n hn x (hx w₀ hw₀).1
  obtain ⟨θ', rfl, -⟩ := TorsionTheta.exists_theta_acts hL.kerPow _ A F _ n hn x' (hx' w₀ hw₀).1
  obtain ⟨w, hw, h⟩ := (hx w₀ hw₀).2 θ rfl
  obtain ⟨w', hw', h'⟩ := (hx' w₀ hw₀).2 θ' rfl
  obtain ⟨e, he⟩ := exists_linearEquiv_expandsF hL.globalFns U F hn w₀ hw₀
  obtain ⟨c, hc, hcs⟩ := exists_smul_of_phiVal p w w' hw hw'
  refine pt_eq_of_proportional hL.secBaseChange A _ hn θ θ'
    (Units.map (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom.toMonoidHom (Units.mk0 c hc))
    fun t u u' hu hu' y J hJ => ?_
  have a := hcs _ _ _
    ((DVR.phiRel_iff hL.globalFns p w hw _ _).1 (h t u _ _ ((he _ _).2 rfl) ((he _ _).2 rfl) hu))
    ((DVR.phiRel_iff hL.globalFns p w' hw' _ _).1 (h' t u' _ _ ((he _ _).2 rfl) ((he _ _).2 rfl) hu'))
  obtain rfl := e.injective (a.trans (e.map_smul c u).symm)
  exact (sval_smul' hJ _ c _).trans (congrArg (· * _) (gs_unit _ y ⊤ trivial
    (Units.map (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom.toMonoidHom (Units.mk0 c hc))))
end GlobalTheory.UnboxQk
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.UnboxQk
open GlobalTheory.BoxFamily GlobalTheory.BoxQk GlobalTheory.TorusExt
theorem exists_isBoxQk_toA : Laws → Laws2 → Laws4 → TwistBaseChangeStatement → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V] (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (t : SAB H (Sp V)) (P : PELUnif (maximalIdeal V) t), P.TorsionIso → ∀ (j : ℕ) (D' : DegData V (maximalIdeal V)) (A' : PolAV (Spec (CommRingCat.of (FractionRing V)))) (G' : Over (Sp V)) [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre P.D.toPre j) (pA : IsPowPolAV A' P.A j) (pG : IsPowGrp G' t.G j) (U' : Unif (maximalIdeal V) D' A' G') (PU : UnifPowOf3 pD pA pG U' P.U) (F : Type) [Field F] [Algebra (FractionRing V) F] [IsAlgClosed F] (k : ℕ), 1 ≤ k → ∀ p' : QkPt D'.toPre F k, ∃ p : Fin j → QkPt P.D.toPre F k, IsBoxQk pD F k p' p ∧ ∀ x' : TFK (R := V) F ⟶ A'.A, QkToAkU U'.toUnifPre F k p' x' → ∀ i, P.ToA F k (p i) (x' ≫ pA.pr i) := by
  intro hL _ _ _ V _ _ _ _ _ E _ _ _ H t P hT j D' A' G' _ _ pD pA pG U' PU F _ _ _ k hk p'
  obtain ⟨p, hp⟩ := exists_unbox pD hL.globalFns P.D.tau_bimult p'
  refine ⟨p, hp, fun x' hx' i => ?_⟩
  obtain ⟨f, hf, -⟩ := hT F k hk
  let x'' : TFK (R := V) F ⟶ A'.A := pA.lim.lift (Fan.mk _ fun i => f (p i))
  have hx : ∀ i, x'' ≫ pA.pr i = f (p i) := fun i => pA.lim.fac (Fan.mk _ fun i => f (p i)) ⟨i⟩
  have h := ProdTorsion.qkToAk_box hL V _ j P.D D' P.A A' t.G G' pD pA pG U' P.U PU
    (expansion_bijective_over_fields hL.globalFns V _ _ _ _ P.U)
    (expansion_bijective_over_fields hL.globalFns V _ _ _ _ U') F k hk p' p hp x'' (fun i => f (p i)) hx
    (fun i => (hf _ _).2 rfl)
  rw [image_unique hL U' F k hk p' x' x'' hx' h, hx]
  exact (hf _ _).2 rfl
end GlobalTheory.UnboxQk
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.ColumnSplit
theorem main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ (P : PELUnif (maximalIdeal T.V) C.I.G), P.TorsionIso → y.IsAlg → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [CharZero F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (n : ℕ) (D' : DegData T.V (maximalIdeal T.V)) (A' : PolAV (Spec (CommRingCat.of T.Fr))) (G' : Over (Sp T.V)) [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre P.D.toPre n) (pA : IsPowPolAV A' P.A n) (pG : IsPowGrp G' C.I.G.G n) (U' : Unif (maximalIdeal T.V) D' A' G') (PU : UnifPowOf3 pD pA pG U' P.U) [Module (𝓞 E) D'.toPre.X] (oD' : D'.toPre.OAct (𝓞 E)), (∀ (a : 𝓞 E) (x : D'.toPre.X) (i : Fin n), pD.xe (a • x) i = a • pD.xe x i) → (∀ (a : 𝓞 E) (i : Fin n), oD'.onB.act a ≫ pD.pw.pr i = pD.pw.pr i ≫ P.oD.onB.act a) → ∀ τ : Frames P.U.LG.L (κ := Fin 1 × Fin (chD C.ch)) C.xT, τ.Gen → IsEL P C.xT C.actT C.eT C.wPT τ → ∀ (α : 𝓞 E) (N : ℕ), 1 ≤ N → α * star α = (N : 𝓞 E) → ∀ (θ₁ : Fam P.D.toPre F 1) (θα₁ : Fam P.D.toPre F (1 * N)), ThFrame P.D ϖ F θ₁ → PullAl P.D F P.oD α 1 N θ₁ θα₁ → ∀ (θ : Fam D'.toPre F 1) (θα : Fam D'.toPre F (1 * N)), ThFrame D' ϖ F θ → PullAl D' F oD' α 1 N θ θα → ∀ (p : QkPt D'.toPre F (1 * N)) (w : LB.Gen (LB.LinComb D'.toPre.P.L (DegPre.lineφ D'.toPre F p.g.b) (DegPre.lineε (1 * N)))) (ζ : F) (x : TFK (R := T.V) F ⟶ A'.A) (t₀ t : Fam D'.toPre F (1 * N)) (q : ℕ) (e : 1 * N = q) (σ' : U'.toUnifPre.SecGF F q) (h : PS F n (chD C.ch)), w.IsGen → ζ ≠ 0 → FinOrd D' F (1 * N) p w ζ → QkToAkU U'.toUnifPre F (1 * N) p x → PhiRel D'.toPre F (1 * N) p w θα t₀ → Fam.IsSmul D'.toPre F ζ t₀ t → U'.toUnifPre.ExpandsG F q σ' (PowGerm.famCast (Dp := D'.toPre) (F := F) e t) → IsGermN P C.xT C.actT C.eT C.wPT pG PU.toUnifPowOf F q σ' h → ∃ (u : F) (p₁ : Fin n → QkPt P.D.toPre F (1 * N)) (w₁ : ∀ i, LB.Gen (LB.LinComb P.D.toPre.P.L (DegPre.lineφ P.D.toPre F (p₁ i).g.b) (DegPre.lineε (1 * N)))) (ζ₁ : Fin n → F) (r₀ r : Fin n → Fam P.D.toPre F (1 * N)) (σ₁ : Fin n → P.U.toUnifPre.SecGF F q) (f : Fin n → PS F 1 (chD C.ch)), v u = 0 ∧ h = u • boxSer f ∧ ∀ i, (w₁ i).IsGen ∧ FinOrd P.D F (1 * N) (p₁ i) (w₁ i) (ζ₁ i) ∧ P.ToA F (1 * N) (p₁ i) (x ≫ pA.pr i) ∧ PhiRel P.D.toPre F (1 * N) (p₁ i) (w₁ i) θα₁ (r₀ i) ∧ Fam.IsSmul P.D.toPre F (ζ₁ i) (r₀ i) (r i) ∧ P.U.toUnifPre.ExpandsG F q (σ₁ i) (PowGerm.famCast (Dp := P.D.toPre) (F := F) e (r i)) ∧ GermA P.U.toUnifPre (κ := Fin 1 × Fin (chD C.ch)) C.xT τ F q (σ₁ i) (f i) := by
  obtain ⟨hL, hL2, -, hL4, -⟩ := GlobalTheory.firstFiveLaws
  have hT := GlobalTheory.twistBaseChange_and_valuation_statements.1
  intro E _ _ _ H Dw l Xo c
  letI := H.starRing
  intro T io y C hTr P hTor _ ϖ hϖ Q _ F _ _ _ _ _ _ v hv n D' A' G' _ _ pD pA pG U' PU _ oD' hx hact τ hτ hEL
    α N hN hα θ₁ θα₁ hθ₁ hθα₁ θ θα hθ hθα p w ζ x t₀ t q e σ' h hw _ hfin hpx hΦt hsm hexp hgerm
  subst e
  have hG := hL.globalFns
  have hk : 1 ≤ 1 * N := by omega
  haveI : CharZero T.V := (algebraMap T.V F).charZero
  obtain ⟨p₁, hp, hp₁⟩ := UnboxQk.exists_isBoxQk_toA hL hL2 hL4 hT T.V E H C.I.G P hTor n D' A' G' pD pA pG U' PU F
    (1 * N) hk p
  have hw₁ : ∀ i, ∃ w₁ : LB.Gen (LB.LinComb P.D.toPre.P.L (DegPre.lineφ P.D.toPre F (p₁ i).g.b)
      (DegPre.lineε (1 * N))), w₁.IsGen := fun i =>
    H1.ClosedPointWeilPower.gen_local_linComb P.D.toPre.P.L P.D.toPre.P.isLB _ _
  choose w₁ hw₁ using hw₁
  choose ζ₁ _ hζ₁ using fun i => H1.finOrdExists_of (phiFun_of hL) (H1.phiPow_of hL) T.V P.D F (1 * N) hk (p₁ i) (w₁ i)
    (hw₁ i)
  choose Φ₁ hΦ₁ using fun i => phiFun_of hL T.V _ P.D F (1 * N) hk (p₁ i) (w₁ i) (hw₁ i)
  obtain ⟨τ₀, hτ₀, hEL₀, hT₀⟩ := frame1St_holds E H T.V C.I.G P _ C.FT C.actT C.ph1T C.ph2T C.syT C.adT C.tgT C.xT C.eT
    C.wPT C.chartT C.frameT C.primT
  have hLB : P.U.LG.L.IsLB := (congrArg RigLB.L P.bundle).symm ▸ C.I.G.PP.isLB
  obtain rfl : τ = τ₀ := funext fun m => TorusExt.gen_ext_val hLB (hτ m) (hτ₀ m) fun y J hJ =>
    (hEL m y J hJ).trans (hEL₀ m y J hJ).symm
  have hz₁ := GlobalTheory.T.universal_statement E H Dw l Xo c T io y C
  obtain ⟨gm₁, -, hgm₁⟩ := PairingLinear.exists_germ_linearMap hL hL2 hL4 hT T.V P.D P.A C.I.G.G P.U _ _ hz₁ τ hτ
    (hT₀ hTr) F (1 * N) hk
  choose σ₁ hσ₁ hf using fun i => hgm₁ (ζ₁ i • Φ₁ i θα₁)
  obtain ⟨bx₁, hbx₁⟩ := exists_boxFam_multilinear hG T.V n P.D.toPre D'.toPre pD F 1
  obtain ⟨bx, hbx⟩ := exists_boxFam_multilinear hG T.V n P.D.toPre D'.toPre pD F (1 * N)
  obtain ⟨u₀, hu₀, hθu⟩ := GlobalTheory.T.thetaFrameFamilies_differ_by_valuationZero_unit T.V ϖ hϖ D' F v hv _ θ
    (BoxFrame.main T.V ϖ hϖ n P.D D' pD F θ₁ _ hθ₁ ((hbx₁ _ _).2 rfl)) hθ
  have hw0 : TraceFormTwistIso D'.toPre oD' H.w0 := GlobalTheory.PsiWZeroProd.main T.V n P.D.toPre D'.toPre pD (𝓞 E)
    (fun a x => funext fun i => hx a x i) P.oD oD' hact H.w0 P.w0
  obtain ⟨pl, -, hpl⟩ := PullLin.exists_pull_linearMap hL T.V D' F (𝓞 E) oD' H.w0 hw0 α N 1 hN le_rfl hα
  have hpull := BoxPull.main hL hL2 hL4 hT T.V n P.D D' pD F (𝓞 E) hx P.oD oD' hact α N 1 hN le_rfl hα
    (fun _ => θ₁) (fun _ => θα₁) _ _ (fun _ => hθα₁) ((hbx₁ _ _).2 rfl) ((hbx _ _).2 rfl)
  have hθα' : θα = u₀ • bx fun _ => θα₁ := by
    rw [(hpl _ _).1 hθα, (hpl _ _).1 hpull, (isSmul_iff _ _ _).1 hθu, map_smul]
  obtain ⟨w', hw', hΦ⟩ := BoxPhi.phiRel_box hG T.V n P.D.toPre D'.toPre pD F (1 * N) p p₁ hp w₁ hw₁
  have hfin' := finOrd_box hL hL2 hL4 hT T.V n P.D D' pD F (1 * N) hk p p₁ hp w₁ w' hw₁ hw' hΦ ζ₁ hζ₁
  obtain ⟨u₁, ⟨m, hm, hum⟩, hu₁⟩ := GlobalTheory.T.finiteOrder_thetaOperators_ratio_rootOfUnity T.V ϖ hϖ D' F (1 * N) hk p w' w (∏ i, ζ₁ i) ζ hw' hw hfin' hfin
  obtain ⟨Φ', hΦ'⟩ := phiFun_of hL T.V _ D' F (1 * N) hk p w' hw'
  have hbΦ : bx (fun i => Φ₁ i θα₁) = Φ' (bx fun _ => θα₁) :=
    (hΦ' _ _).1 (hΦ _ _ _ _ (fun i => (hΦ₁ i _ _).2 rfl) ((hbx _ _).2 rfl) ((hbx _ _).2 rfl))
  have ht : t = (u₁ * u₀) • bx fun i => ζ₁ i • Φ₁ i θα₁ := by
    rw [(isSmul_iff _ _ _).1 (hu₁ θα _ _ t₀ t ((hΦ' _ _).2 rfl) ((isSmul_iff _ _ _).2 rfl) hΦt hsm), hθα', map_smul,
      MultilinearMap.map_smul_univ, hbΦ, smul_comm (∏ i, ζ₁ i) u₀, smul_smul]
  obtain ⟨τn, hτn, hτT, hiff⟩ := frameNSt_holds E H T.V C.I.G P _ C.FT C.actT C.ph1T C.ph2T C.syT C.adT C.tgT C.xT C.eT
    C.wPT C.chartT C.frameT C.primT n D' A' G' pD pA pG U' PU
  have hz := GlobalTheory.T.universalJets_power_product T.V C.I.G.G G' n _ pG C.xT hz₁
  obtain ⟨gm, hgm, hgmex⟩ := PairingLinear.exists_germ_linearMap hL hL2 hL4 hT T.V D' A' G' U' _ _ hz τn hτn (hτT hTr)
    F (1 * N) hk
  obtain ⟨σb, hσb, -⟩ := hgmex (bx fun i => ζ₁ i • Φ₁ i θα₁)
  have hbox := boxGermSt_holds hL hL2 hL4 hT E H T.V C.I.G P (chD C.ch) C.FT C.actT C.ph1T C.ph2T C.syT C.adT C.tgT C.xT
    C.eT C.wPT C.chartT C.frameT C.primT τ hτ hEL n D' A' G' pD pA pG U' PU F (1 * N) hk σ₁ _ _ σb _
    (fun i => ⟨hσ₁ i, hf i⟩) ((hbx _ _).2 rfl) hσb
  refine ⟨u₁ * u₀, p₁, w₁, ζ₁, fun i => Φ₁ i θα₁, fun i => ζ₁ i • Φ₁ i θα₁, σ₁, fun i => gm₁ (ζ₁ i • Φ₁ i θα₁), ?_, ?_,
    fun i => ⟨hw₁ i, hζ₁ i, hp₁ x hpx i, (hΦ₁ i _ _).2 rfl, (isSmul_iff _ _ _).2 rfl, hσ₁ i, hf i⟩⟩
  · rw [AddValuation.map_mul, hu₀, val_eq_zero_of_pow_eq_one v hm hum, add_zero]
  · rw [hgm t σ' h hexp ((hiff F _ σ' h).1 hgerm), hgm _ σb _ hσb ((hiff F _ σb _).1 hbox), ht, map_smul]
end GlobalTheory.ColumnSplit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.SymActExpansion
theorem exists_root_of_unity (hL : Laws) {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {D : DegData V (maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G)
    {F : Type} [Field F] [Algebra (FractionRing V) F] {k : ℕ} (hk : 1 ≤ k)
    {W : LB.Iso (A.L.pull U.gen.hom.left) (U.LG.L.pull (pullback.fst G.hom (jK V)))} (hW : W.IsGen)
    (θ : ThetaGrp A.A A.L (k : ℤ) (TFK (R := V) F)) {p : QkPt D.toPre F k} (hp : QkToAkU U.toUnifPre F k p θ.pt)
    (hc : LB.Gen.Corr A.L _ _ _ _ (Out.powGen A.A A.L (k : ℤ) θ k) (LB.oneGen A.L))
    {t t' : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := V) F))} {s s₀ s₁ : Fam D.toPre F k}
    (hs : U.ExpandsF F k W t s) (hact : IsActOf A.A A.L (k : ℤ) θ t t')
    {w : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k))} (hw : w.IsGen) {ζ : F}
    (hf : FinOrd D F k p w ζ) (r₀ : PhiRel D.toPre F k p w s s₀) (r₁ : Fam.IsSmul D.toPre F ζ s₀ s₁) :
    ∃ (u : F) (s' : Fam D.toPre F k), (∃ m : ℕ, 0 < m ∧ u ^ m = 1) ∧ Fam.IsSmul D.toPre F u s₁ s' ∧
      U.ExpandsF F k W t' s' := by
  obtain ⟨hx, hp⟩ := hp W hW
  obtain ⟨w₀, hw₀, hΦθ⟩ := hp θ rfl
  obtain ⟨hB₁, hB₂⟩ := expansion_bijective_over_fields hL.globalFns V (maximalIdeal V) D A G U F k hk W hW
  obtain ⟨Φ₀, hΦ⟩ := phiFun_of hL V (maximalIdeal V) D F k hk p w₀ hw₀
  obtain ⟨Φ, hΦw⟩ := phiFun_of hL V (maximalIdeal V) D F k hk p w hw
  choose act hact' using fun x : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := V) F)) =>
    (VVRank.exists_isTwistPull A.A A.isLB θ.isGen x : ∃ y, IsActOf A.A A.L (k : ℤ) θ x y)
  have key : ∀ i : ℕ, U.ExpandsF F k W (act^[i] t) (((Φ₀ : Module.End F (Fam D.toPre F k)) ^ i) s) := by
    intro i
    induction i with
    | zero => exact hs
    | succ i ih =>
      obtain ⟨s₁, hs₁, -⟩ := hB₁ (act^[i + 1] t)
      have h₁ := (hΦ _ _).1 (hΦθ _ _ _ _ ih hs₁ (by rw [Function.iterate_succ_apply']; exact hact' _))
      rw [pow_succ', Module.End.mul_apply, ← h₁]; exact hs₁
  have hcyc := thetaGrp_act_iterate_eq_of_pow_eq_one _ A.A A.L A.isLB (k : ℤ) _ θ k hx hc
    (fun i => act^[i.val] t) (fun i => by
      show IsActOf _ _ _ _ (act^[i.val] t) (act^[i.val + 1] t)
      rw [Function.iterate_succ_apply']; exact hact' _)
  have he : act^[k] t = t := by
    have ext : ∀ a b : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := V) F)), (∀ j, a.f j = b.f j) → a = b := by
      rintro ⟨a, _⟩ ⟨b, _⟩ h
      obtain rfl : a = b := funext h
      rfl
    exact ext _ _ hcyc
  have h₅ := key k
  rw [he] at h₅
  have h₆ : ((Φ₀ : Module.End F (Fam D.toPre F k)) ^ k) s = s := (hB₁ t).unique h₅ hs
  obtain ⟨s', hs', -⟩ := hB₁ t'
  obtain rfl : s' = Φ₀ s := (hΦ _ _).1 (hΦθ _ _ _ _ hs hs' hact)
  obtain rfl : s₀ = Φ s := (hΦw _ _).1 r₀
  obtain rfl : s₁ = ζ • Φ s := (DVR.isSmul_iff _ _ _).1 r₁
  obtain ⟨M, hM, hζ⟩ := (ThetaFinOrd.finOrd_iff p w ζ Φ hΦw).1 hf
  obtain ⟨c, rfl⟩ := ThetaFinOrd.exists_scalar hL.globalFns p w₀ w hw₀ hw Φ₀ Φ (fun _ => (hΦ _ _).2 rfl)
    (fun _ => (hΦw _ _).2 rfl)
  by_cases h0 : s = 0
  · refine ⟨1, _, ⟨1, one_pos, one_pow _⟩, (DVR.isSmul_iff _ _ _).2 ?_, hs'⟩
    simp [h0]
  have a₁ : ∀ n : ℕ, (((c • Φ : Module.End F (Fam D.toPre F k)) ^ k) ^ n) s = s := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Module.End.mul_apply, h₆, ih]
  have a₂ : ((ζ • Φ : Module.End F (Fam D.toPre F k)) ^ (k * M)) s = s := by
    rw [mul_comm k M, pow_mul, hζ, one_pow]; rfl
  have a₃ := a₁ M
  rw [← pow_mul] at a₃
  rw [smul_pow, LinearMap.smul_apply] at a₂ a₃
  have hkM : 0 < k * M := Nat.mul_pos hk hM
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hkM.ne', zero_smul] at a₂
    exact h0 a₂.symm
  have hv : ((Φ : Module.End F (Fam D.toPre F k)) ^ (k * M)) s ≠ 0 := fun e => by
    rw [e, smul_zero] at a₂
    exact h0 a₂.symm
  have a₄ : c ^ (k * M) = ζ ^ (k * M) := smul_left_injective F hv (a₃.trans a₂.symm)
  refine ⟨c / ζ, _, ⟨k * M, hkM, by rw [div_pow, a₄, div_self (pow_ne_zero _ hζ0)]⟩,
    (DVR.isSmul_iff _ _ _).2 ?_, hs'⟩
  rw [smul_smul, div_mul_cancel₀ _ hζ0, LinearMap.smul_apply]
end GlobalTheory.SymActExpansion
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.SymActExpansion
open scoped CategoryTheory.Obj
theorem exists_expandsG_of_isSymAct : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] (xF : Sp F ⟶ Xo.X), xF = spMap (algebraMap T.Fr F) ≫ (letI := io.toAlgebra; y.x) → ∀ (q : ℕ), 1 ≤ q → ∀ (σ σ' : P.U.toUnifPre.SecGF F q) (hh hh' : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF))) (s t₀ t : Fam P.D.toPre F q) (x : TFK (R := T.V) F ⟶ P.A.A) (b : ptO Xo xF ⟶ Xo.univ.t.G) (p : QkPt P.D.toPre F q) (w : LB.Gen (LB.LinComb P.D.toPre.P.L (DegPre.lineφ P.D.toPre F p.g.b) (DegPre.lineε q))) (ζ : F), SecTieF I P F xF q σ hh → SecTieF I P F xF q σ' hh' → P.U.toUnifPre.ExpandsG F q σ s → IsSymAct Xo.univ.t.G Xo.univ.t.PP q b hh hh' → PtTieF I P F xF x b → P.ToA F q p x → w.IsGen → FinOrd P.D F q p w ζ → PhiRel P.D.toPre F q p w s t₀ → Fam.IsSmul P.D.toPre F ζ t₀ t → ∃ (u : F) (t' : Fam P.D.toPre F q), (∃ m : ℕ, 0 < m ∧ u ^ m = 1) ∧ Fam.IsSmul P.D.toPre F u t t' ∧ P.U.toUnifPre.ExpandsG F q σ' t' := by
  intro E _ _ _ H Dw l Xo c T io y I P F _ _ _ xF hxF q hq σ σ' hh hh' s t₀ t x b p w ζ tσ tσ' hσ
    ⟨_, U, hU, hUa⟩ ⟨r, hr, hr1, hr2⟩ hp hw hf r₀ r₁
  letI := H.starRing
  letI := io.toAlgebra
  have hL : Laws := abelianSchemeLaws_all.1
  have := P.U.gen_hom
  have := P.A.isAb.comm
  have gpG : IsGrpPullback P.A.A I.G.G (jK T.V) (P.U.gen.inv.left ≫ pullback.fst I.G.G.hom (jK T.V)) := by
    have : IsMonHom P.U.gen.symm.hom := by show IsMonHom P.U.gen.inv; infer_instance
    exact ((isGrpPullback_of_iso P.U.gen.symm).comp (isGrpPullback_pullback I.G.G (jK T.V))).congr
      (Category.id_comp _) rfl
  obtain ⟨e, he, eφ⟩ := grpPullback_iso gpG I.m2.cart
  have gp : IsGrpPullback P.A.A Xo.univ.t.G y.x (e.hom.left ≫ I.m1.φ) :=
    ((isGrpPullback_of_iso e).comp I.m1.cart).congr (Category.id_comp _) rfl
  have i₁ : P.U.gen.inv.left ≫ P.U.gen.hom.left = 𝟙 _ := by rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  have i₂ : P.U.gen.hom.left ≫ P.U.gen.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id, Over.id_left]
  have h₀ := Xo.univ.t.PP.isLB
  obtain ⟨W, ω, hW, hω, rel⟩ := exists_isos h₀ I.t'.PP.isLB P.U.LG.isLB P.A.isLB I.rig1.1
    (isoCast_isGen (congrArg RigLB.L P.bundle).symm _ I.rig2.1) i₁ i₂ eφ P.U.ext
  have hr' : r = x.left ≫ e.hom.left := by
    refine I.m2.cart.1.hom_ext ?_ ?_
    · rw [Category.assoc, eφ]
      exact hr2.trans (by rw [Over.comp_left, Category.assoc])
    · rw [Category.assoc, Over.w, Over.w]
      exact hr
  have hx : (𝟙 (Sp F) : (TFK (R := T.V) F).left ⟶ (ptO Xo xF).left) ≫ b.left = x.left ≫ e.hom.left ≫ I.m1.φ := by
    rw [← Category.assoc, ← hr', hr1]
    exact Category.id_comp _
  have hb := TranslMove.base_comm gp (T := TFK (R := T.V) F) (T₀ := ptO Xo xF) (τ := 𝟙 (Sp F)) (x := x) (x₀ := b) hx
  obtain ⟨Ψ, h₁, h₂⟩ : ∃ Ψ : (TFK (R := T.V) F ⊗ P.A.A).left ⟶ (ptO Xo xF ⊗ Xo.univ.t.G).left,
      Ψ ≫ (fst _ Xo.univ.t.G).left = (fst _ P.A.A).left ≫ 𝟙 (Sp F) ∧
        Ψ ≫ (snd _ Xo.univ.t.G).left = (snd _ P.A.A).left ≫ e.hom.left ≫ I.m1.φ :=
    ⟨pullback.lift ((fst _ P.A.A).left ≫ 𝟙 (Sp F)) ((snd _ P.A.A).left ≫ e.hom.left ≫ I.m1.φ) (by
      rw [Category.assoc, Category.assoc, hb, gp.1.w, ← Category.assoc, ← Category.assoc, Over.w, Over.w]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨θ, hθ, a⟩ := TranslMove.exists_symLift gp (T := TFK (R := T.V) F) (T₀ := ptO Xo xF) (τ := 𝟙 (Sp F)) h₀ P.A.isLB hω h₁ h₂
    (fun θ => TranslMove.pt_pow_eq_one hL.kerPow P.A q rfl θ) hx hU
  obtain ⟨t₁, R₁⟩ : ∃ t₁ : LB.Sec (LPow P.A.A P.A.L (q : ℤ) (TFK (R := T.V) F)), TranslMove.SecRel ω Ψ hh t₁ := by
    obtain ⟨s, hs⟩ := ConstFam.exists_secThrough (φ' := fun _ : Fin 1 => (snd (TFK (R := T.V) F) P.A.A).left)
      (φ := fun _ => (snd (ptO Xo xF) Xo.univ.t.G).left) (ε := fun _ => (q : ℤ)) hω h₀ P.A.isLB (fun _ => h₂.symm) hh
    refine ⟨s, fun Z r z J J' hJ hJ' => (hs.sval (fun _ => h₂.symm) r hJ hJ').trans ?_⟩
    rw [Fin.prod_univ_one]
    rfl
  obtain ⟨t₂, act, R₂⟩ := a _ _ _ hUa R₁
  have g₁ : (P.U.genF F).left ≫ (snd (TFK (R := T.V) F) P.A.A).left =
      (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ P.U.gen.hom.left := by
    rw [← Over.comp_left, lift_snd, Over.comp_left]
  have g₂ : (P.U.genF F).left ≫ (fst (TFK (R := T.V) F) P.A.A).left =
      (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left := by
    rw [← Over.comp_left, lift_fst]
  have key : ∀ (σ : P.U.toUnifPre.SecGF F q) (hh : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF)))
      (t : LB.Sec (LPow P.A.A P.A.L (q : ℤ) (TFK (R := T.V) F))), SecTieF I P F xF q σ hh →
      TranslMove.SecRel ω Ψ hh t → GeneratorPullback.IsoRelM P.A.L P.U.LG.L P.U.gen.hom.left (pullback.fst I.G.G.hom (jK T.V)) W
        (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left q
        (snd (TFK (R := T.V) F) P.A.A).left (P.U.genF F).left t
        (UnifPre.gFK (R := T.V) (G := I.G.G) F) (𝟙 _) σ := by
    intro σ hh t tσ R
    refine BoxExpansion.isoRel_of_val P.A.isLB P.U.LG.isLB g₁ (Category.id_comp _) fun z JA JG hJA hJG => ?_
    obtain ⟨J₀, hJ₀⟩ := TranslMove.exists_good_pt h₀ z
    obtain ⟨J', hJ'⟩ := TranslMove.exists_good_pt I.t'.PP.isLB z
    obtain ⟨m, hm⟩ : ∃ m, m = (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left := ⟨_, rfl⟩
    have c₂ : ((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m2.φ = m ≫ pullback.fst I.G.G.hom (jK T.V) := by
      rw [Category.assoc, eφ, Category.assoc, ← Category.assoc P.U.gen.hom.left, i₂, Category.id_comp]
    have a₁ := tσ.2 _ ((m ≫ P.U.gen.hom.left) ≫ e.hom.left) (𝟙 _) ((P.U.genF F).left ≫ Ψ)
      (by rw [c₂, hm, Category.id_comp])
      (by rw [Category.assoc, h₂, ← Category.assoc, g₁, hm]; simp only [Category.assoc])
      (by rw [Category.assoc, h₁, ← Category.assoc, g₂, Category.id_comp]; exact (Category.comp_id _).symm)
      (by
        rw [← Category.assoc, Category.assoc _ Ψ, h₁, ← Category.assoc, g₂, Category.assoc _ e.hom.left, Over.w,
          Category.assoc m, Over.w, hm, Over.w]
        exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Over.w (fst (TFK (R := T.V) F) _)))
      z J₀ JG (J' ((m ≫ P.U.gen.hom.left) ≫ e.hom.left)) hJ₀ hJG (hJ' _)
    have a₂ := R _ (P.U.genF F).left z J₀ JA hJ₀ hJA
    have a₃ := rel _ m z (J₀ (((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m1.φ))
      (J' ((m ≫ P.U.gen.hom.left) ≫ e.hom.left)) (JG (((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m2.φ))
      (JA (m ≫ P.U.gen.hom.left)) (hJ₀ (((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m1.φ))
      (hJ' ((m ≫ P.U.gen.hom.left) ≫ e.hom.left)) (hJG (((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m2.φ))
      (hJA (m ≫ P.U.gen.hom.left))
    rw [g₁, ← hm, TranslMove.wv, ← Category.assoc _ e.hom.left, zpow_natCast] at a₂
    rw [← hm, ← c₂]
    have alg : ∀ {S : Type} [CommRing S] (n : ℕ) (o w₂ W w₁ : Sˣ) (s h t : S), o * w₂ = W * w₁ →
        h = (o ^ n).val * t → s * w₁.val ^ n = h * w₂.val ^ n → s = (W ^ n).val * t := by
      intro S _ n o w₂ W w₁ s h t e₁ e₂ e₃
      refine (Units.mul_left_inj (w₁ ^ n)).1 ?_
      rw [mul_right_comm, ← Units.val_mul, ← mul_pow, ← e₁, mul_pow, Units.val_mul, mul_right_comm, ← e₂,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, e₃]
    exact alg q _ _ _ _ _ _ _ a₃ a₂ a₁
  obtain ⟨u, s', hu, hs, σ'', k₁, k₂⟩ := exists_root_of_unity hL P.U hq hW θ (hθ.pt_eq ▸ hp) hθ.pow_eq
    ⟨σ, key σ hh t₁ tσ R₁, hσ⟩ act hw hf r₀ r₁
  obtain rfl : σ' = σ'' := FieldBaseChange.sec_ext' P.U.LG.isLB fun z JG hJG => by
    obtain ⟨JA, hJA⟩ := TranslMove.exists_good_pt P.A.isLB z
    have a₁ := BoxExpansion.isoRel_val (key σ' hh' t₂ tσ' R₂) (𝟙 _) z hJA hJG
    have a₂ := BoxExpansion.isoRel_val k₁ (𝟙 _) z hJA hJG
    have := a₁.trans a₂.symm
    rwa [Category.id_comp] at this
  exact ⟨u, s', hu, hs, k₂⟩
end GlobalTheory.SymActExpansion
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.symmetric_lift_acts_root_of_unity_on_expansions : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] (xF : Sp F ⟶ Xo.X), xF = spMap (algebraMap T.Fr F) ≫ (letI := io.toAlgebra; y.x) → ∀ (q : ℕ), 1 ≤ q → ∀ (σ σ' : P.U.toUnifPre.SecGF F q) (hh hh' : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF))) (s t₀ t : Fam P.D.toPre F q) (x : TFK (R := T.V) F ⟶ P.A.A) (b : ptO Xo xF ⟶ Xo.univ.t.G) (p : QkPt P.D.toPre F q) (w : LB.Gen (LB.LinComb P.D.toPre.P.L (DegPre.lineφ P.D.toPre F p.g.b) (DegPre.lineε q))) (ζ : F), SecTieF I P F xF q σ hh → SecTieF I P F xF q σ' hh' → P.U.toUnifPre.ExpandsG F q σ s → IsSymAct Xo.univ.t.G Xo.univ.t.PP q b hh hh' → PtTieF I P F xF x b → P.ToA F q p x → w.IsGen → FinOrd P.D F q p w ζ → PhiRel P.D.toPre F q p w s t₀ → Fam.IsSmul P.D.toPre F ζ t₀ t → ∃ (u : F) (t' : Fam P.D.toPre F q), (∃ m : ℕ, 0 < m ∧ u ^ m = 1) ∧ Fam.IsSmul P.D.toPre F u t t' ∧ P.U.toUnifPre.ExpandsG F q σ' t' := by
  first | exact @GlobalTheory.SymActExpansion.exists_expandsG_of_isSymAct | exact GlobalTheory.SymActExpansion.exists_expandsG_of_isSymAct | (intros; apply GlobalTheory.SymActExpansion.exists_expandsG_of_isSymAct <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaLocalDomain
open GlobalTheory.IndivisibleSection
theorem secBGenerates_of_isUnit {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I} {k : ℕ}
    {α : D.toPre.X} {b g : D.toPre.SecB k α} (hb : SecBGenerates (D := D) k α b) {a₀ : R} (hu : IsUnit a₀)
    (ha₀ : SecIsMul D.toPre.P.A.hom a₀ g b) : SecBGenerates (D := D) k α g := by
  have hL := D.toPre.P.isLB
  have tr : ∀ {a c : R} {s t w : D.toPre.SecB k α}, SecIsMul D.toPre.P.A.hom a s t →
      SecIsMul D.toPre.P.A.hom c t w → SecIsMul D.toPre.P.A.hom (a * c) s w := fun h h' =>
    secIsMul_of_sval hL fun y J hJ => by
      rw [sval_of_secIsMul h _ y hJ, sval_of_secIsMul h' _ y hJ, Category.id_comp, cst_mul', _root_.mul_assoc]
  obtain ⟨u, rfl⟩ := hu
  have hinv : SecIsMul D.toPre.P.A.hom (↑u⁻¹ : R) b g := secIsMul_of_sval hL fun y J hJ => by
    rw [sval_of_secIsMul ha₀ _ y hJ, Category.id_comp, ← _root_.mul_assoc, ← cst_mul', Units.inv_mul, cst_one',
      _root_.one_mul]
  intro s
  obtain ⟨a, ha, hau⟩ := hb s
  refine ⟨a * ↑u⁻¹, tr ha hinv, fun a' ha' => ?_⟩
  rw [← hau _ (tr ha' ha₀), Units.mul_inv_cancel_right]
end GlobalTheory.ThetaLocalDomain
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaLocalDomain
open GlobalTheory.IndivisibleSection
theorem main : Laws → ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R), I ≤ maximalIdeal R → ∀ (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : Unif I D A G) (s : H0 U.LG.L 1), NonzeroOnSpecial U s → IsTheta U s := by
  intro hLaws R _ _ _ _ I hI D A G _ _ U s hs
  obtain ⟨sK, hsK⟩ := exists_pull_val U.LG.isLB s (pullback.fst G.hom (jK R))
    (φ' := fun _ : Fin 1 => pullback.fst G.hom (jK R)) (ε' := fun _ => ((1 : ℕ) : ℤ))
    (fun U _ h => by simp only [Category.comp_id])
  obtain ⟨E, hE, -⟩ := (U.expand 1 le_rfl).1 sK
  obtain ⟨g, hg, hgE⟩ := GlobalTheory.T.expansion_integralSection_integral_noetherianLocal R I hI D A G U.toUnifPre 1 s sK
    (SectionScalarValuation.secScal_of_sval U.LG.isLB fun y J hJ => (hsK _ _ y J hJ).symm) E hE
  obtain ⟨b, hb⟩ := exists_secBGenerates hLaws.secBaseChange R I D
  obtain ⟨a, ha, -⟩ := hb (g 0)
  have hu : IsUnit a := by
    by_contra hn
    obtain ⟨j, hj⟩ := hs
    refine hj (vanish_of_terms_mem hI U.toUnifPre 0 1 s g (hg 0) (fun α => ?_) j)
    rw [zero_add, pow_one]
    by_cases hα : α = 0
    · subst hα
      exact ⟨a, hn, b, ha⟩
    · obtain ⟨c, hc, g', hg'⟩ := GlobalTheory.LevelOneIdeal.main hLaws.globalFns R I D E g hgE α hα
      exact ⟨c, hI hc, g', hg'⟩
  exact fun e => ⟨g, hg e, secBGenerates_of_isUnit hb hu ha⟩
end GlobalTheory.ThetaLocalDomain
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaSectionTest
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
theorem nonzero_and_spans (hG : GlobalFnsSt) (hS : SecBaseChangeSt) [IsNoetherianRing R] (hI : I ≤ maximalIdeal R)
    (U : Unif I D A G) {ϑ : H0 U.LG.L 1} (hϑ : IsTheta U ϑ) :
    (∃ g, G.hom g = closedPoint R ∧ g ∈ nonzeroLocus ϑ) ∧ ∀ σ : H0 U.LG.L 1, ∃ b : R, SecIsMul G.hom b σ ϑ := by
  obtain ⟨sK, hsK⟩ := exists_pull_val U.LG.isLB ϑ (pullback.fst G.hom (jK R))
    (φ' := fun _ : Fin 1 => pullback.fst G.hom (jK R)) (ε' := fun _ => ((1 : ℕ) : ℤ))
    (fun U _ h => by simp only [Category.comp_id])
  obtain ⟨E, hE, -⟩ := (U.expand 1 le_rfl).1 sK
  obtain ⟨g, hg, hgE⟩ := IntegralExpansionLocal.main R I hI D A G U.toUnifPre 1 ϑ sK
    (SectionScalarValuation.secScal_of_sval U.LG.isLB fun y J hJ => (hsK _ _ y J hJ).symm) E hE
  obtain ⟨f, hf, hgen⟩ := hϑ 0
  obtain ⟨th, x, hx, hn⟩ := exists_nonzero_closed hS D.toPre
  obtain ⟨y, rfl⟩ := exists_group_pt hI U.toUnifPre 0 x hx
  obtain ⟨J, hJ⟩ := exists_good' D.toPre.P.isLB y
  obtain ⟨c, hc, -⟩ := hgen th
  have hfu : IsUnit (sval (f 0) (pGl U.toUnifPre 0) y J) := by
    have := isUnit_sval th _ y hn hJ
    rw [sval_of_secIsMul hc _ y hJ] at this
    exact isUnit_of_mul_isUnit_right this
  obtain ⟨a, ha, -⟩ := hgen (g 0)
  let g' : ∀ α, SecBMod D.toPre 1 α := g
  let f' : ∀ α, SecBMod D.toPre 1 α := f
  let θ : SecOver G.hom (LB.LinComb U.LG.L (K := Fin 1) (fun _ => 𝟙 G.left) (fun _ => ((1 : ℕ) : ℤ))) := ϑ
  have hE₀ := expandsAt_add U.toUnifPre (σ := θ) (f := g') (hg 0) (expandsAt_smul U.toUnifPre (-1 : R) (σ := θ) (f := f') hf)
  have h₁ := WeightDvd.dvd_on_group U.toUnifPre 0 1 0 _ θ _ ((secIsMul_iff _ _ _ _).2
    (by rw [neg_one_smul, add_neg_cancel, zero_smul])) hE₀ 0 y J hJ
  have h₂ : (g' + (-1 : R) • f') 0 = (a - 1) • f' 0 := by
    rw [Pi.add_apply, Pi.smul_apply, sub_smul, sub_eq_add_neg, neg_smul, ← (secIsMul_iff _ _ (g' 0) (f' 0)).1 ha]
  rw [h₂, GermDiv.cst_zero, zero_dvd_iff, sval_of_secIsMul ((secIsMul_iff _ _ _ _).2 rfl) _ y hJ,
    hfu.mul_left_eq_zero, cst_sub, cst_one', sub_eq_zero] at h₁
  have hgu : IsUnit (sval (g 0) (pGl U.toUnifPre 0) y J) := by
    rw [sval_of_secIsMul ha _ y hJ, h₁, _root_.one_mul]; exact hfu
  have h0 : ∃ x, D.toPre.P.A.hom x = closedPoint R ∧ x ∈ nonzeroLocus (g 0) :=
    ⟨_, hx, (SectionBaseChange.mem_nonzeroLocus _ _).2 ⟨_, hJ.mem _ _, (isUnit_gs_iff _ y _ (hJ.mem _ _) _).1 hgu⟩⟩
  refine ⟨exists_mem_nonzeroLocus hI U.toUnifPre (hg 0) h0 (LevelOneIdeal.main hG R I D E g hgE), fun σ => ?_⟩
  obtain ⟨b, hb⟩ := exists_eq_smul_group hG hI U (σ := θ) (f := g') hg
    (fun α => (secScal_one_iff D.toPre E α _).1 (hgE α)) (exists_eq_smul hS D.toPre _ h0) σ
  exact ⟨b, (secIsMul_iff _ _ _ _).2 hb⟩
end GlobalTheory.ThetaSectionTest
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaSectionTest
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
theorem exists_isTheta_of_dvr (hLaws : Laws) (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (D : DegData V (maximalIdeal V)) (A : PolAV (Spec (CommRingCat.of (FractionRing V))))
    (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G) :
    ∃ ϑ : H0 U.LG.L 1, IsTheta U ϑ ∧ ∀ s : H0 U.LG.L 1, ∃ b : V, SecIsMul G.hom b s ϑ := by
  have hG := hLaws.globalFns
  obtain ⟨th, hth⟩ := exists_nonzero_closed hLaws.secBaseChange D.toPre
  obtain ⟨Φ, hΦ, -⟩ := FamFree.exists_fam_single (F := FractionRing V) hG D.tau_bimult le_rfl 0
    (resF D.toPre (FractionRing V) 1 0 th)
  have h₀ := (secScal_one_iff D.toPre Φ 0 th).2 hΦ.symm
  have ex : ∀ α, ∃ g : D.toPre.SecB 1 α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing V) α)
      (DegPre.famε 1) (Φ.s α) (D.toPre.famφB α) (DegPre.famε 1) g (DegPre.prB D.toPre (FractionRing V)).left 1 :=
    fun α => by
      by_cases hα : α = 0
      · subst hα
        exact ⟨th, h₀⟩
      · obtain ⟨a, -, g, g', -, h₂⟩ := exists_integral_term hG D Φ th h₀ α hα
        exact ⟨g, h₂⟩
  choose fam hfam using ex
  obtain rfl : fam 0 = th := resF_injective D.toPre (FractionRing V) 1 0
    (((secScal_one_iff D.toPre Φ 0 _).1 (hfam 0)).trans hΦ)
  obtain ⟨σ, hσ⟩ := IntegralExpansion.main hLaws V D A G U 1 le_rfl Φ fam hfam
  obtain ⟨g, hg, hn⟩ := exists_mem_nonzeroLocus le_rfl U.toUnifPre (hσ 0) hth
    (LevelOneIdeal.main hG V _ D Φ fam hfam)
  have h := ThetaLocalDomain.main hLaws V _ le_rfl D A G U σ (nonzeroOnSpecial_of_mem U σ g hg hn)
  exact ⟨σ, h, (nonzero_and_spans hG hLaws.secBaseChange le_rfl U h).2⟩
end GlobalTheory.ThetaSectionTest
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaSectionTest
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
theorem unit_mul_iff_nonzero (hG : GlobalFnsSt) (hS : SecBaseChangeSt) [IsNoetherianRing R] (hI : I ≤ maximalIdeal R)
    (U : Unif I D A G) {ϑ : H0 U.LG.L 1} (hϑ : IsTheta U ϑ) (σ : H0 U.LG.L 1) :
    (∃ u : Rˣ, SecIsMul G.hom (u : R) σ ϑ) ↔ NonzeroOnSpecial U σ := by
  obtain ⟨⟨g, hg, hn⟩, hsp⟩ := nonzero_and_spans hG hS hI U hϑ
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨J, hJ⟩ := exists_good' U.LG.isLB g
    have e := sval_of_secIsMul hu (𝟙 _) g hJ
    have hc : IsUnit (cst (𝟙 _ ≫ G.hom) g u.val) :=
      IsUnit.of_mul_eq_one (cst (𝟙 _ ≫ G.hom) g u⁻¹.val) (by rw [← cst_mul', u.mul_inv, cst_one'])
    exact nonzeroOnSpecial_of_mem U σ g hg ((SectionBaseChange.mem_nonzeroLocus σ _).2 ⟨_, hJ.mem _ (𝟙 _),
      (e ▸ hc.mul (isUnit_sval ϑ (𝟙 _) g hn hJ) : IsUnit (sval σ _ g J))⟩)
  · intro h
    obtain ⟨b, hb⟩ := hsp σ
    obtain ⟨u, rfl⟩ := isUnit_of_nonzeroOnSpecial U hb h
    exact ⟨u, hb⟩
end GlobalTheory.ThetaSectionTest
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaSectionTest
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
theorem spans_iff_nonzero (hG : GlobalFnsSt) (hS : SecBaseChangeSt) [IsNoetherianRing R] (hI : I ≤ maximalIdeal R)
    (U : Unif I D A G) {ϑ : H0 U.LG.L 1} (hϑ : IsTheta U ϑ) (σ : H0 U.LG.L 1) :
    (∀ s : H0 U.LG.L 1, ∃ b : R, SecIsMul G.hom b s σ) ↔ NonzeroOnSpecial U σ := by
  have h₁ : NonzeroOnSpecial U ϑ := (unit_mul_iff_nonzero hG hS hI U hϑ ϑ).1
    ⟨1, (secIsMul_iff _ _ _ _).2 (one_smul R _).symm⟩
  obtain ⟨-, hsp⟩ := nonzero_and_spans hG hS hI U hϑ
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h ϑ
    obtain ⟨c, hc⟩ := hsp σ
    have hu := isUnit_of_nonzeroOnSpecial U (IntegralExpansion.SecIsMul.comp hb hc) h₁
    obtain ⟨u, rfl⟩ := isUnit_of_mul_isUnit_right hu
    exact (unit_mul_iff_nonzero hG hS hI U hϑ σ).1 ⟨u, hc⟩
  · intro h s
    obtain ⟨u, hu⟩ := (unit_mul_iff_nonzero hG hS hI U hϑ σ).2 h
    obtain ⟨b, hb⟩ := hsp s
    refine ⟨b * u⁻¹.val, (secIsMul_iff _ _ _ _).2 ?_⟩
    refine ((secIsMul_iff _ _ _ _).1 hb).trans (Eq.symm ?_)
    refine (congrArg _ ((secIsMul_iff _ _ _ _).1 hu)).trans ((smul_smul _ _ _).trans ?_)
    rw [Units.inv_mul_cancel_right]
end GlobalTheory.ThetaSectionTest
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.GeneratorFrame
theorem thFrame_of_spanning (hL : Laws) {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
    (hϖ : Irreducible ϖ) {D : DegData V (maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G)
    (ϑ : H0 U.LG.L 1) (hsp : ∀ s : H0 U.LG.L 1, ∃ b : V, SecIsMul G.hom b s ϑ)
    (F : Type) [Field F] [Algebra (FractionRing V) F] (σ : U.toUnifPre.SecGF F 1)
    (hσ : GeneratorPullback.SecScal U.LG.L (fun _ : Fin 1 => UnifPre.gFK (R := V) (G := G) F) (fun _ => ((1 : ℕ) : ℤ)) σ
      (fun _ : Fin 1 => 𝟙 G.left) (fun _ => ((1 : ℕ) : ℤ)) ϑ (UnifPre.gFK (R := V) (G := G) F) 1)
    (θ : Fam D.toPre F 1) (hθ : U.toUnifPre.ExpandsG F 1 σ θ) : ThFrame D ϖ F θ := by
  obtain ⟨ϑ₀, h₀, -⟩ := ThetaSectionTest.exists_isTheta_of_dvr hL V D A G U
  have hϑ : IsTheta U ϑ := ThetaLocalDomain.main hL V _ le_rfl D A G U ϑ
    ((ThetaSectionTest.spans_iff_nonzero hL.globalFns hL.secBaseChange le_rfl U h₀ ϑ).1 hsp)
  obtain ⟨sK, hsK⟩ := IndivisibleSection.exists_pull_val U.LG.isLB ϑ (pullback.fst G.hom (jK V))
    (φ' := fun _ : Fin 1 => pullback.fst G.hom (jK V)) (ε' := fun _ => ((1 : ℕ) : ℤ))
    (fun U _ h => by simp only [Category.comp_id])
  obtain ⟨E, hE, -⟩ := (U.expand 1 le_rfl).1 sK
  obtain ⟨g, hgE, hg⟩ := GlobalTheory.T.expansion_of_integral_section_is_integral V ϖ hϖ D A G U.toUnifPre 1 ϑ sK
    (SectionScalarValuation.secScal_of_sval U.LG.isLB fun y J hJ => (hsK _ _ y J hJ).symm) E hE
  obtain ⟨θ', hθ'⟩ := FamBaseChange.main hL.globalFns V (maximalIdeal V) D 1 E g hg F
  have hx : U.toUnifPre.ExpandsG F 1 σ θ' := ⟨1, fun _ => 1, fun _ => ϑ, fun _ => g, fun _ e => hgE e,
    secLin_of_secScal _ hσ, fun α => secLin_of_secScal _ (hθ' α)⟩
  obtain rfl : θ = θ' :=
    ((FieldBaseChange.expandsG_bijective U.toUnifPre F hL.globalFns le_rfl (U.expand 1 le_rfl)).1 σ).unique hθ hx
  refine ⟨g 0, θ.s 0, hθ' 0, fun _ => rfl, ?_⟩
  rintro ⟨g', hg''⟩
  have hg' : SecIsMul D.toPre.P.A.hom ϖ (g 0) g' := hg''
  obtain ⟨f, hfE, hf⟩ := hϑ 0
  have hd := GlobalTheory.expandsAt_sub V _ D A G U.toUnifPre 0 1 ϑ ϑ SecOps.secZero f g
    (fun α => SecOps.secAdd (f α) (SecOps.secNeg (g α))) (fun j => (sub_self _).symm)
    (fun α j => (sub_eq_add_neg _ _).symm) hfE (hgE 0)
  obtain ⟨h, hh⟩ := (GlobalTheory.ExtDiv.main V ϖ hϖ D A G U.toUnifPre 0 1 0 _).1
    (WeightPf.weightIndep V _ D A G U.toUnifPre 0 1 _ _ (fun j => map_zero _) hd 0)
  rw [zero_add, pow_one] at hh
  refine hϖ.not_isUnit (ThetaNu.isUnit_of_generates (t := SecOps.secAdd h g') hf fun j => ?_)
  have e₁ : (f 0).f j + - (g 0).f j = _ := hh j
  have e₂ := hg' j
  show _ = _ * (h.f j + g'.f j)
  rw [mul_add, ← e₁, ← e₂, neg_add_cancel_right]
end GlobalTheory.GeneratorFrame
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.GeneratorFrame
theorem main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (ϖ : T.V), Irreducible ϖ → ∀ (F : Type) [Field F] [Algebra T.Fr F], letI := io.toAlgebra; letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra; ∀ (φ : T.Fr →ₐ[c.F] F), φ.toRingHom = algebraMap T.Fr F → ∀ (yF : FrPt Xo c F), FrMap φ y yF → ∀ (σ : P.U.toUnifPre.SecGF F 1) (θ : Fam P.D.toPre F 1), SecTieF I P F yF.x 1 σ yF.s → P.U.toUnifPre.ExpandsG F 1 σ θ → ThFrame P.D ϖ F θ := by
  intro E _ _ _ H Dw l Xo c T io y I P ϖ hϖ F _ _ φ hφ yF hy σ θ ht hθ
  let _ := io.toAlgebra
  let _ : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra
  obtain ⟨hx, -, pm, hp₁, hp₂, hpm⟩ := hy
  rw [hφ] at hx hp₂
  obtain ⟨ϑ, hsp, hϑ⟩ := exists_spanning I.G.G.hom (congrArg RigLB.L P.bundle).symm I.θ
    (fun s => (I.θgen s).exists) I.m2.φ I.w2 I.σ I.θ2 I.maps2 I.pull
  refine thFrame_of_spanning GlobalTheory.firstFiveLaws.1 hϖ P.U ϑ hsp F σ
    (SectionScalarValuation.secScal_of_sval P.U.LG.isLB fun z J₂ hJ₂ => ?_) θ hθ
  let a : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ Sp F :=
    (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left
  have w : UnifPre.gFK (R := T.V) (G := I.G.G) F ≫ I.G.G.hom =
      (a ≫ spMap (algebraMap T.Fr F)) ≫ spMap (algebraMap T.V T.Fr) := by
    have e₁ : (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ pullback.snd I.G.G.hom (jK T.V) =
        a ≫ spMap (algebraMap T.Fr F) :=
      (Over.w (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).trans
        (Over.w (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).symm
    rw [← e₁]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
  obtain ⟨r, hr₁, hr₂⟩ : ∃ r : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ I.t'.G.left,
      r ≫ I.m2.φ = UnifPre.gFK (R := T.V) (G := I.G.G) F ∧ r ≫ I.t'.G.hom = a ≫ spMap (algebraMap T.Fr F) :=
    ⟨I.m2.cart.1.lift _ _ w, I.m2.cart.1.lift_fst _ _ w, I.m2.cart.1.lift_snd _ _ w⟩
  have w₁ : I.m1.φ ≫ Xo.univ.t.G.hom = I.t'.G.hom ≫ y.x := I.m1.cart.1.w
  obtain ⟨g, hg₁, hg₂⟩ : ∃ g : I.t'.G.left ⟶ Gx y.x, g ≫ (snd (Over.mk y.x) Xo.univ.t.G).left = I.m1.φ ∧
      g ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = I.t'.G.hom :=
    ⟨pullback.lift (f := y.x) (g := Xo.univ.t.G.hom) _ _ w₁.symm, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  have w₂ : a ≫ yF.x = (r ≫ I.m1.φ) ≫ Xo.univ.t.G.hom := by
    rw [Category.assoc, w₁, ← Category.assoc, hr₂, hx, Category.assoc]
  obtain ⟨zU, hz₁, hz₂⟩ : ∃ zU : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ Gx yF.x,
      zU ≫ (snd (Over.mk yF.x) Xo.univ.t.G).left = r ≫ I.m1.φ ∧ zU ≫ (fst (Over.mk yF.x) Xo.univ.t.G).left = a :=
    ⟨pullback.lift (f := yF.x) (g := Xo.univ.t.G.hom) _ _ w₂, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  have hz₃ : zU ≫ (fst (Over.mk yF.x) Xo.univ.t.G).left ≫ spMap (algebraMap T.Fr F) = r ≫ I.t'.G.hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz₂).trans hr₂.symm)
  have hc : zU ≫ pm = r ≫ g := by
    refine pullback.hom_ext (f := y.x) (g := Xo.univ.t.G.hom) ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (zU ≫ ·) hp₂).trans (hz₃.trans
        ((congrArg (r ≫ ·) hg₂).symm.trans (Category.assoc _ _ _).symm)))
    · exact (Category.assoc _ _ _).trans ((congrArg (zU ≫ ·) hp₁).trans (hz₁.trans
        ((congrArg (r ≫ ·) hg₁).symm.trans (Category.assoc _ _ _).symm)))
  choose J₁ hJ₁ using fun χ : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ Xo.univ.t.G.left =>
    exists_chart Xo.univ.t.PP.isLB (χ z)
  obtain ⟨j', hj'⟩ := exists_chart I.t'.PP.isLB (r z)
  have key := ht.2 _ r (𝟙 _) zU ((Category.id_comp _).trans hr₁.symm) hz₁ ((Category.id_comp _).trans hz₂.symm) hz₃
    z J₁ J₂ j' hJ₁ hJ₂ hj'
  have h₁ : r z ∈ (Xo.univ.t.PP.L.pull I.m1.φ).U (fun _ => J₁ (r ≫ I.m1.φ)) := mem_pull.2 (hJ₁ (r ≫ I.m1.φ))
  have le₁ : (Xo.univ.t.PP.L.pull I.m1.φ).U (fun _ => J₁ (r ≫ I.m1.φ)) ≤
      g ⁻¹ᵁ (PPx y.x).U (fun _ => J₁ (r ≫ I.m1.φ)) := fun x hx => Set.mem_iInter.2 fun _ => by
    have := mem_pull.1 hx
    rw [← hg₁] at this ⊢
    exact this
  have le₂ : (PPx yF.x).U (fun _ => J₁ (r ≫ I.m1.φ)) ≤ pm ⁻¹ᵁ (PPx y.x).U (fun _ => J₁ (r ≫ I.m1.φ)) :=
    fun x hx => Set.mem_iInter.2 fun _ => by
      have : (snd (Over.mk yF.x) Xo.univ.t.G).left x ∈ Xo.univ.t.PP.L.U (J₁ (r ≫ I.m1.φ)) := Set.mem_iInter.1 hx 0
      rw [← hp₁] at this
      exact this
  have h₂ : zU z ∈ (PPx yF.x).U (fun _ => J₁ (r ≫ I.m1.φ)) := Set.mem_iInter.2 fun _ => by
    have := hJ₁ (r ≫ I.m1.φ)
    generalize J₁ (r ≫ I.m1.φ) = i at this ⊢
    rw [← hz₁] at this
    exact this
  have v₁ : sval yF.s zU z J₁ = (gv I.w1 r z (fun _ => J₁ (r ≫ I.m1.φ)) j').val * gs r z _ (I.σ.f j') := by
    refine Eq.trans ?_ (gs_isoMaps I.maps1 r z _ j' h₁ hj')
    refine (sval_of yF.s zU z J₁ (fun _ => J₁ (r ≫ I.m1.φ)) (fun _ => congrArg J₁ hz₁)).trans ?_
    refine (congrArg (gs zU z _) (hpm _ le₂).symm).trans ((gs_appLE' zU pm z _ _ le₂ h₂ _).trans ?_)
    rw [hc]
    exact ((congrArg (gs r z _) (I.gen1 g hg₁ hg₂ _ le₁)).trans (gs_appLE' r g z _ _ le₁ h₁ _)).symm
  refine ((congrArg (fun q => sval ϑ q z J₂) ((Category.id_comp _).trans hr₁.symm)).trans
    (hϑ _ r z J₂ j' hJ₂ hj')).trans ?_
  rw [pow_one, pow_one] at key
  refine (Units.mul_left_inj (gv I.w1 r z (fun _ => J₁ (r ≫ I.m1.φ)) j')).1 (Eq.trans ?_ key.symm)
  refine Eq.trans ?_ (congrArg (· * _) v₁.symm)
  ring
end GlobalTheory.GeneratorFrame
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.thetaFrame_expansion_framedPoint_generator : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (ϖ : T.V), Irreducible ϖ → ∀ (F : Type) [Field F] [Algebra T.Fr F], letI := io.toAlgebra; letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra; ∀ (φ : T.Fr →ₐ[c.F] F), φ.toRingHom = algebraMap T.Fr F → ∀ (yF : FrPt Xo c F), FrMap φ y yF → ∀ (σ : P.U.toUnifPre.SecGF F 1) (θ : Fam P.D.toPre F 1), SecTieF I P F yF.x 1 σ yF.s → P.U.toUnifPre.ExpandsG F 1 σ θ → ThFrame P.D ϖ F θ := by
  first | exact @GlobalTheory.GeneratorFrame.main | exact GlobalTheory.GeneratorFrame.main | (intros; apply GlobalTheory.GeneratorFrame.main <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.OneColTranslate
theorem oneColumn_translate : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (ϖ : T.V), Irreducible ϖ → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F], letI := io.toAlgebra; letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra; ∀ (φ : T.Fr →ₐ[c.F] F), φ.toRingHom = algebraMap T.Fr F → ∀ (yF : FrPt Xo c F), FrMap φ y yF → ∀ (α : 𝓞 E) (N : ℕ), Odd N → α * star α = (N : 𝓞 E) → ∃ (θ₁ : Fam P.D.toPre F 1) (θα₁ : Fam P.D.toPre F (1 * N)), ThFrame P.D ϖ F θ₁ ∧ PullAl P.D F P.oD α 1 N θ₁ θα₁ ∧ ∀ (p : QkPt P.D.toPre F (1 * N)) (w : LB.Gen (LB.LinComb P.D.toPre.P.L (DegPre.lineφ P.D.toPre F p.g.b) (DegPre.lineε (1 * N)))) (ζ : F) (x : TFK (R := T.V) F ⟶ P.A.A) (r₀ r : Fam P.D.toPre F (1 * N)) (σ : P.U.toUnifPre.SecGF F N), w.IsGen → FinOrd P.D F (1 * N) p w ζ → P.ToA F (1 * N) p x → x ≫ P.oA.act (star α) = 1 → PhiRel P.D.toPre F (1 * N) p w θα₁ r₀ → Fam.IsSmul P.D.toPre F ζ r₀ r → P.U.toUnifPre.ExpandsG F N σ (PowGerm.famCast (Dp := P.D.toPre) (F := F) (one_mul N) r) → ∃ (u : F) (b : ptO Xo yF.x ⟶ Xo.univ.t.G) (hh : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (N : ℤ) (ptO Xo yF.x))) (σ₀ : P.U.toUnifPre.SecGF F N), (∃ m : ℕ, 0 < m ∧ u ^ m = 1) ∧ b ≫ Xo.univ.t.act.act (star α) = 1 ∧ IsTransPull Xo.univ.t.G Xo.univ.t.PP (Xo.univ.t.act.act α) N yF.s b hh ∧ SecTieF I P F yF.x N σ₀ hh ∧ ∀ jj, σ.f jj = resTop ((LB.LinComb P.U.LG.L (K := Fin 1) (fun _ => UnifPre.gFK (R := T.V) (G := I.G.G) F) (fun _ => (N : ℤ))).U jj) (scal (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left u) * σ₀.f jj := by
  intro E _ _ _ H Dw l Xo c T io y I P ϖ hϖ F _ _ _ φ hφ yF hyF α N hN hα
  letI := H.starRing
  letI := io.toAlgebra
  letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra
  have hLL := GlobalTheory.firstFiveLaws
  have hL : Laws := hLL.1
  have hN1 : 1 ≤ N := hN.pos
  have hx : yF.x = spMap (algebraMap T.Fr F) ≫ (letI := io.toAlgebra; y.x) := by
    have h1 := hyF.1
    rw [hφ] at h1
    exact h1
  have hbij := GlobalTheory.expandsG_bijective_of_dvr hL hLL.2.1 hLL.2.2.2.1
    GlobalTheory.twistBaseChange_and_valuation_statements.1 T.V P.D P.A I.G.G P.U F
  have hsec := GlobalTheory.T.powPullbackSec_modelUniversal_bijective E H Dw l Xo c T io y I P F yF.x hx
  obtain ⟨σs, hσs, -⟩ := (hsec 1).2.1 yF.s
  obtain ⟨θ₁, hθ₁, -⟩ := (hbij 1 le_rfl).1 σs
  obtain ⟨π, -, hπ⟩ := GlobalTheory.PullLin.exists_pull_linearMap hL T.V P.D F (𝓞 E) P.oD H.w0 P.w0 α N 1 hN1 le_rfl hα
  have hpull : PullAl P.D F P.oD α 1 N θ₁ (π θ₁) := (hπ _ _).2 rfl
  refine ⟨θ₁, π θ₁, GlobalTheory.T.thetaFrame_expansion_framedPoint_generator E H Dw l Xo c T io y I P ϖ hϖ F φ hφ yF hyF σs θ₁ hσs hθ₁, hpull, ?_⟩
  intro p w ζ x r₀ r σ hw hfin hto hxk hphi hsm hσ
  obtain ⟨e, he, hea⟩ := GlobalTheory.T.exists_mulEquiv_uniformisedPoints_universal E H Dw l Xo c T io y I P F yF.x hx
  have hb : e x ≫ Xo.univ.t.act.act (star α) = 1 := by rw [← hea, hxk, map_one]
  have hbN : e x ^ N = 1 := pow_eq_one_of_act _ _ α (star α) N hα hb
  obtain ⟨hh, hhh⟩ := GlobalTheory.T.exists_translated_normalisedPullback_section E H Dw l Xo c F yF.x α N hN hα yF.s (e x) hbN
  obtain ⟨h₁, hnp, hsym⟩ := id hhh
  obtain ⟨σ₁, hσ₁, -⟩ := (hsec N).2.1 h₁
  obtain ⟨σ₀, hσ₀, -⟩ := (hsec N).2.1 hh
  have hex₁ := GlobalTheory.T.normalisedPullback_section_expands_family E H Dw l Xo c T io y I P F yF.x hx α N 1 N (_root_.one_mul N) hα hN1 (Or.inl rfl)
    σs yF.s θ₁ σ₁ h₁ (π θ₁) hσs hθ₁ hnp hσ₁ hpull
  have key : ∀ (q : ℕ) (eq : q = N) (θ : Fam P.D.toPre F q) (p : QkPt P.D.toPre F q)
      (w : LB.Gen (LB.LinComb P.D.toPre.P.L (DegPre.lineφ P.D.toPre F p.g.b) (DegPre.lineε q)))
      (r₀ r : Fam P.D.toPre F q),
      P.U.toUnifPre.ExpandsG F N σ₁ (PowGerm.famCast (Dp := P.D.toPre) (F := F) eq θ) →
      w.IsGen → FinOrd P.D F q p w ζ → P.ToA F q p x → PhiRel P.D.toPre F q p w θ r₀ →
      Fam.IsSmul P.D.toPre F ζ r₀ r →
      ∃ (u : F) (t' : Fam P.D.toPre F N), (∃ m : ℕ, 0 < m ∧ u ^ m = 1) ∧
        Fam.IsSmul P.D.toPre F u (PowGerm.famCast (Dp := P.D.toPre) (F := F) eq r) t' ∧
        P.U.toUnifPre.ExpandsG F N σ₀ t' := by
    intro q eq
    obtain rfl : N = q := eq.symm
    intro θ p w r₀ r hθ hw hfin hto hphi hsm
    exact GlobalTheory.T.symmetric_lift_acts_root_of_unity_on_expansions E H Dw l Xo c T io y I P F yF.x hx N hN1 σ₁ σ₀ h₁ hh θ r₀ r x (e x) p w ζ hσ₁ hσ₀ hθ hsym
      ((he _ _).2 rfl) hto hw hfin hphi hsm
  obtain ⟨u, t', ⟨m, hm, hum⟩, hut, hex₀⟩ := key (1 * N) (one_mul N) (π θ₁) p w r₀ r hex₁ hw hfin hto hphi hsm
  have hu : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hum
    exact zero_ne_one hum
  rw [isSmul_iff] at hut
  let σ' : P.U.toUnifPre.SecGF F N := SecOps.secScale
    (Out.scal (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left u⁻¹) σ₀
  have hex' := GlobalTheory.GroupExpansionLinear.expandsG_sum T.V P.D P.A I.G.G P.U F N 1 (fun _ => u⁻¹) (fun _ => σ₀)
    (fun _ => t') σ' (fun _ => hex₀) (fun jj => by rw [Fin.sum_univ_one]; rfl)
  rw [Fin.sum_univ_one, hut, smul_smul, inv_mul_cancel₀ hu, one_smul] at hex'
  have hσσ : σ = σ' := ((hbij N hN1).2 _).unique hσ hex'
  refine ⟨u⁻¹, e x, hh, σ₀, ⟨m, hm, by rw [inv_pow, hum, inv_one]⟩, hb, hhh, hσ₀, fun jj => ?_⟩
  rw [hσσ]
  rfl
end GlobalTheory.OneColTranslate
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem exists_pull [StarRing (𝓞 E)] (nab : NabV Xo c) (hnab : IsNab Xo c nab)
    {S T : Type} [CommRing S] [Algebra c.F S] [Field T] [Algebra c.F T] (ψ : S →ₐ[c.F] T)
    (y : FrPt Xo c S) (z : FrPt Xo c T) (hm : FrMap ψ y z) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (x : Fin n → Dw.La)
    (P : MvPolynomial (LtN Dw n) c.F) (hP : P ∈ harmA c a n)
    (F : Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((l.M : ℤ) ^ 2) (ptO Xo y.x)))
    (hF : ∀ b, IsVtOver Xo.univ.t.G Xo.univ.t.PP l.M (KilledBy Xo (l.Mb ^ 2)) y.s (levPt Xo y.x (x b)) (F b)) :
    ∃ F' : Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((l.M : ℤ) ^ 2) (ptO Xo z.x)),
      (∀ b, IsVtOver Xo.univ.t.G Xo.univ.t.PP l.M (KilledBy Xo (l.Mb ^ 2)) z.s (levPt Xo z.x (x b)) (F' b)) ∧
      ψ (thExpr Xo c nab y P F) = thExpr Xo c nab z P F' := by
  let h : ptO Xo z.x ⟶ ptO Xo y.x := Over.homMk (spMap ψ.toRingHom) hm.1.symm
  choose F' hF' using fun b => GermD.exists_pullSec Xo.univ.t.G Xo.univ.t.PP.L ((l.M : ℤ) ^ 2)
    (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) (F b)
  refine ⟨F', fun b => ?_, ?_⟩
  · have e : h ≫ levPt Xo y.x (x b) = levPt Xo z.x (x b) := by
      unfold levPt
      rw [← Category.assoc, comp_toUnit]
    rw [← e]
    exact (GlobalTheory.VtBaseChange.isVtOver_isUUOver_baseChange E H Dw l Xo l.M (l.Mb ^ 2) _ _ h y.s z.s
      (GlobalTheory.FramedBaseChange.isPullSec ψ hm h rfl) (F b) (F' b) (hF' b)).1 _ (hF b)
  · unfold thExpr
    rw [map_mul, AlgHom.commutes,
      GlobalTheory.T.harmonicConnectionValue_baseChange_field E H Dw l Xo c nab hnab S T ψ y z hm h rfl a n P hP.1 l.M F F' hF']
end GlobalTheory.ThetaField
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem thetaValue_natural_field : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)] (nab : NabV Xo c), IsNab Xo c nab → ∀ (S T : Type) [CommRing S] [Algebra c.F S] [Field T] [Algebra c.F T] (φ : S →ₐ[c.F] T) (y0 : FrPt Xo c S) (y : FrPt Xo c T), FrMap φ y0 y → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (x : Fin n → Dw.La) (P : MvPolynomial (LtN Dw n) c.F), P ∈ harmA c a n → ∀ v0 w, ThValAt Xo c nab y0 x P v0 → ThValAt Xo c nab y x P w → φ v0 = w := by
  intro E _ _ _ H Dw l Xo c _ nab hnab S T _ _ _ _ φ y0 y hφ a n x P hP v0 w hv hw
  have hL : Laws := GlobalTheory.firstFiveLaws.1
  obtain ⟨S₁, i₁, j₁, φ₁, y₁, F₁, hff₁, hm₁, hV₁, he₁⟩ := hv
  obtain ⟨T₁, i₂, j₂, κ, y₂, F₂, hff₂, hm₂, hV₂, he₂⟩ := hw
  obtain ⟨U, iU, jU, ψ₁, ψ₂, hcomm, -, hinj⟩ :=
    exists_faithfullyFlat_pushout c.F S T₁ S₁ (κ.comp φ) φ₁ hff₁
  have hκ : Function.Injective κ := hff₂.injective
  haveI : Nontrivial U := (hinj.comp hκ).nontrivial
  obtain ⟨K, iK, jK, ⟨π⟩⟩ := exists_algHom_field c.F U
  have hψ : (π.comp ψ₁).comp (κ.comp φ) = (π.comp ψ₂).comp φ₁ := by
    rw [AlgHom.comp_assoc, hcomm, AlgHom.comp_assoc]
  obtain ⟨z, hz1⟩ := GlobalTheory.FramedBaseChange.exists_frMap hL E H Dw l Xo c T₁ K (π.comp ψ₁) y₂
  have hz : FrMap ((π.comp ψ₂).comp φ₁) y0 z :=
    hψ ▸ GlobalTheory.FramedBaseChange.trans (κ.comp φ) (π.comp ψ₁) (FramedBaseChange.trans φ κ hφ hm₂) hz1
  have hz2 : FrMap (π.comp ψ₂) y₁ z := GlobalTheory.FramedBaseChange.cancel φ₁ (π.comp ψ₂) hm₁ hz
  obtain ⟨G1, w1, e1⟩ := exists_pull nab hnab (π.comp ψ₁) y₂ z hz1 a n x P hP F₂ hV₂
  obtain ⟨G2, w2, e2⟩ := exists_pull nab hnab (π.comp ψ₂) y₁ z hz2 a n x P hP F₁ hV₁
  have hG : G1 = G2 := funext fun b => vtUniq_obj hL.globalFns Xo.univ (w1 b) (w2 b)
  apply ((π.comp ψ₁).comp κ).toRingHom.injective
  change (π.comp ψ₁) (κ (φ v0)) = (π.comp ψ₁) (κ w)
  rw [he₂, e1, hG, ← e2, ← he₁]
  exact AlgHom.congr_fun hψ v0
end GlobalTheory.ThetaField
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.PtTie
theorem evI_eq_thExpr_ext : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (nab : NabV Xo c), IsNab Xo c nab → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (F : Type) [Field F] [Algebra T.Fr F], letI := io.toAlgebra; letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra; ∀ (φ : T.Fr →ₐ[c.F] F), φ.toRingHom = algebraMap T.Fr F → ∀ (yF : FrPt Xo c F), FrMap φ y.1 yF → ∀ (a : ((E →+* ℂ) × ℕ → ℕ)) (n : ℕ) (xx : Fin n → Dw.La) (Pp : MvPolynomial (LtN Dw n) c.F), Pp ∈ harmA c a n → ∀ Fs : Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((l.M : ℤ) ^ 2) (ptO Xo yF.x)), (∀ i, IsVtOver Xo.univ.t.G Xo.univ.t.PP l.M (KilledBy Xo (l.Mb ^ 2)) yF.s (levPt Xo yF.x (xx i)) (Fs i)) → ∀ f, IsThRule Xo c nab xx Pp f → algebraMap T.Fr F (evI y f) = thExpr Xo c nab yF Pp Fs := by
  intro E _ _ _ H Dw l Xo c nab hnab T io y F _ _ φ hφ yF hm a n xx Pp hP Fs hFs f hf
  letI := H.starRing
  letI := io.toAlgebra
  letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra
  have hyT := y.2.1
  unfold evI evR evalAt
  rw [dif_pos hyT]
  have hm0 := hyT.choose_spec.choose_spec.choose_spec
  have hv0 := hf hyT.choose hyT.choose_spec.choose_spec.choose
  have hvF : ThValAt Xo c nab yF xx Pp (thExpr Xo c nab yF Pp Fs) :=
    ⟨F, inferInstance, inferInstance, AlgHom.id c.F F, yF, Fs, ?_, GlobalTheory.FramedBaseChange.refl yF, hFs, rfl⟩
  · have key := GlobalTheory.ThetaField.thetaValue_natural_field E H Dw l Xo c nab hnab _ F (φ.comp _) _ yF
      (GlobalTheory.FramedBaseChange.trans _ φ hm0 hm) a n xx Pp hP _ _ hv0 hvF
    refine Eq.trans ?_ key
    exact (congrArg (fun g : T.Fr →+* F => g _) hφ).symm
  · exact RingHom.FaithfullyFlat.of_bijective Function.bijective_id
end GlobalTheory.PtTie
end
section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.PtTie
set_option maxHeartbeats 1600000
theorem harmonicValue_translate : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (nab : NabV Xo c), IsNab Xo c nab → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ (P : PELUnif (maximalIdeal T.V) C.I.G), P.TorsionIso → y.IsAlg → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [CharZero F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (n : ℕ) (D' : DegData T.V (maximalIdeal T.V)) (A' : PolAV (Spec (CommRingCat.of T.Fr))) (G' : Over (Sp T.V)) [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre P.D.toPre n) (pA : IsPowPolAV A' P.A n) (pG : IsPowGrp G' C.I.G.G n) (U' : Unif (maximalIdeal T.V) D' A' G') (PU : UnifPowOf3 pD pA pG U' P.U) [Module (𝓞 E) D'.toPre.X] (oD' : D'.toPre.OAct (𝓞 E)), (∀ (a : 𝓞 E) (x : D'.toPre.X) (i : Fin n), pD.xe (a • x) i = a • pD.xe x i) → (∀ (a : 𝓞 E) (i : Fin n), oD'.onB.act a ≫ pD.pw.pr i = pD.pw.pr i ≫ P.oD.onB.act a) → ∀ (α : 𝓞 E) (N : ℕ), N = l.M → α * star α = (N : 𝓞 E) → l.Mb = Ideal.span {star α} → ∀ (θ : Fam D'.toPre F 1) (θα : Fam D'.toPre F (1 * N)), ThFrame D' ϖ F θ → PullAl D' F oD' α 1 N θ θα → ∀ (p : QkPt D'.toPre F (1 * N)) (w : LB.Gen (LB.LinComb D'.toPre.P.L (DegPre.lineφ D'.toPre F p.g.b) (DegPre.lineε (1 * N)))) (ζ : F) (x : TFK (R := T.V) F ⟶ A'.A) (t₀ t : Fam D'.toPre F (1 * N)) (q : ℕ) (e : 1 * N = q) (σ' : U'.toUnifPre.SecGF F q) (h : PS F n (chD C.ch)), w.IsGen → ζ ≠ 0 → FinOrd D' F (1 * N) p w ζ → QkToAkU U'.toUnifPre F (1 * N) p x → PhiRel D'.toPre F (1 * N) p w θα t₀ → Fam.IsSmul D'.toPre F ζ t₀ t → U'.toUnifPre.ExpandsG F q σ' (PowGerm.famCast (Dp := D'.toPre) (F := F) e t) → IsGermN P C.xT C.actT C.eT C.wPT pG PU.toUnifPowOf F q σ' h → (∀ k, x ≫ pA.pr k ≫ P.oA.act (star α) = 1) → letI := io.toAlgebra; ∃ (xx : Fin n → Dw.La) (u : F), v u = 0 ∧ ∀ (a : ((E →+* ℂ) × ℕ → ℕ)) (Pp : MvPolynomial (LtN Dw n) c.F), Pp ∈ harmA c a n → ∀ f, IsThRule Xo c nab xx Pp f → nabValN C.ch.B F (MvPowerSeries.map (algebraMap T.Fr F) C.ch.h) H.w0 q h (fun ℓ : LtN Dw n => ℓ.2.2) (fun (ℓ : LtN Dw n) i => algebraMap T.Fr F (C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩ i)) (MvPolynomial.map ((algebraMap T.Fr F).comp io) Pp) = u * algebraMap T.Fr F (io (nrm Dw c a α) * evI y f) := by
  intro E _ _ _ H Dw l Xo c nab hnab T io y C hFT P hTors hAlg ϖ hϖ Q hQ F _ _ _ _ _ _ v hv n D' A' G' _ _ pD pA pG
    U' PU _ oD' hxe hoD α N hN hα hMb θ θα hθ hθα p w ζ x t₀ t q e σ' h hw hζ hFin hQk hPhi hSm hExp hGerm hx
  letI := H.starRing
  letI := io.toAlgebra
  subst hN
  obtain rfl : q = l.M := by rw [← e, Nat.one_mul]
  have hodd : Odd l.M := l.odd
  have h1 : 1 ≤ l.M := le_trans (by norm_num) l.three_le

  obtain ⟨τ, hτG, hτEL, hτT⟩ := frame1St_holds E H T.V C.I.G P (chD C.ch) C.FT C.actT C.ph1T C.ph2T C.syT C.adT C.tgT
    C.xT C.eT C.wPT C.15 C.17 C.18
  have hUJ : IsUnivJ C.I.G.G (Fin 1 × Fin (chD C.ch)) C.xT := GlobalTheory.T.universal_statement E H Dw l Xo c T io y C
  have hAG := GlobalTheory.GermBasic.main T.V _ _ _ P.U _ C.xT hUJ τ hτG F l.M

  letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra
  let φ : T.Fr →ₐ[c.F] F := { algebraMap T.Fr F with commutes' := fun _ => rfl }
  obtain ⟨yF, hyF⟩ := GlobalTheory.FramedBaseChange.exists_frMap GlobalTheory.firstFiveLaws.1 E H Dw l Xo c T.Fr F φ y.1

  obtain ⟨θ₁, θα₁, hθ₁, hθα₁, hcol⟩ := GlobalTheory.OneColTranslate.oneColumn_translate E H Dw l Xo c T io y.1 C.I P ϖ hϖ F φ rfl
    yF hyF α l.M hodd hα

  obtain ⟨u₀, p₁, w₁, ζ₁, r₀, r, σ₁, f, hu₀, hhf, hcols⟩ := GlobalTheory.ColumnSplit.main E H Dw l Xo c T io y C hFT P hTors hAlg
    ϖ hϖ Q hQ F v hv n D' A' G' pD pA pG U' PU oD' hxe hoD τ hτG hτEL α l.M h1 hα θ₁ θα₁ hθ₁ hθα₁ θ θα hθ hθα p w ζ x t₀
    t l.M e σ' h hw hζ hFin hQk hPhi hSm hExp hGerm
  have hall := fun i => hcol (p₁ i) (w₁ i) (ζ₁ i) (x ≫ pA.pr i) (r₀ i) (r i) (σ₁ i) (hcols i).1 (hcols i).2.1
    (hcols i).2.2.1 ((Category.assoc _ _ _).trans (hx i)) (hcols i).2.2.2.1 (hcols i).2.2.2.2.1 (hcols i).2.2.2.2.2.1
  choose U B HH S0 hU hB hTP hTie hσ using hall

  have hex : ∀ i, ∃ g, GermA P.U.toUnifPre C.xT τ F l.M (S0 i) g := fun i => hAG.2.2 (hτT hFT) (S0 i)
  choose f' hf' using hex
  have hff : ∀ i, f i = U i • f' i := by
    intro i
    have hlin := hAG.2.1 1 (fun _ => U i) (fun _ => S0 i) (fun _ => f' i) (σ₁ i) (fun _ => hf' i)
      (by intro jj; rw [Fin.sum_univ_one]; exact hσ i jj)
    have := hAG.1 (σ₁ i) _ _ (hcols i).2.2.2.2.2.2 hlin
    rw [Fin.sum_univ_one] at this
    exact this
  have hh2 : h = (u₀ * ∏ i, U i) • boxSer f' := by
    rw [hhf, show f = fun i => U i • f' i from funext hff, boxSer_smul, smul_smul]
  have hv0 : v (u₀ * ∏ i, U i) = 0 := by
    rw [AddValuation.map_mul, hu₀, zero_add]
    refine addVal_prod_eq_zero v Finset.univ U (fun i => ?_)
    obtain ⟨m, hm, hum⟩ := hU i
    exact addVal_eq_zero_of_pow_eq_one v (U i) m hm hum

  have hT := GlobalTheory.harmonic_value_of_tied_sections E H Dw l Xo c nab hnab T io y C P τ hτG hτEL F φ rfl yF hyF l.M n S0
    HH f' hTie hf'
  obtain ⟨xx, Fs, hFs, hA⟩ := GlobalTheory.AlphaForm.alphaForm_at_point E H Dw l Xo c nab hnab F yF α hα hMb n B HH hB hTP
  refine ⟨xx, u₀ * ∏ i, U i, hv0, ?_⟩
  intro a Pp hP fth hth
  have h9918 := GlobalTheory.PtTie.evI_eq_thExpr_ext E H Dw l Xo c nab hnab T io y F φ rfl yF hyF a n xx Pp hP Fs hFs fth hth
  have key : ∀ (g : PS F n (chD C.ch)) (s : F),
      nabValN C.ch.B F (MvPowerSeries.map (algebraMap T.Fr F) C.ch.h) H.w0 l.M (s • g) (fun ℓ : LtN Dw n => ℓ.2.2)
        (fun (ℓ : LtN Dw n) i => algebraMap T.Fr F (C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩ i))
        (MvPolynomial.map ((algebraMap T.Fr F).comp io) Pp) =
      s * nabValN C.ch.B F (MvPowerSeries.map (algebraMap T.Fr F) C.ch.h) H.w0 l.M g (fun ℓ : LtN Dw n => ℓ.2.2)
        (fun (ℓ : LtN Dw n) i => algebraMap T.Fr F (C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩ i))
        (MvPolynomial.map ((algebraMap T.Fr F).comp io) Pp) := by
    intro g s
    have := (GlobalTheory.PowGerm.nabJet _ _ _ C.ch.B F (MvPowerSeries.map (algebraMap T.Fr F) C.ch.h) H.w0 l.M n (LtN Dw n)
      (fun ℓ : LtN Dw n => ℓ.2.2) (fun (ℓ : LtN Dw n) i => algebraMap T.Fr F (C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩ i))).2.1
      (MvPolynomial.map ((algebraMap T.Fr F).comp io) Pp) (Fin 1) (fun _ => s) (fun _ => g)
    simp only [Fin.sum_univ_one] at this
    exact this
  have hT' := hT a Pp hP
  rw [hA a Pp hP] at hT'
  rw [hh2, key, map_mul, h9918]
  exact congrArg (fun z => (u₀ * ∏ i, U i) * z) hT'.symm
end GlobalTheory.PtTie
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open IsDedekindDomain
namespace GlobalTheory
theorem value_translate_pullback_eq_generator : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l),
 letI := H.starRing
 ∀ (nab : NabV Xo c), IsNab Xo c nab → ThValTot Xo c nab → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ (P : PELUnif (maximalIdeal T.V) C.I.G), P.TorsionIso → y.IsAlg → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [CharZero F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (n : ℕ) (D' : DegData T.V (maximalIdeal T.V)) (A' : PolAV (Spec (CommRingCat.of T.Fr))) (G' : Over (Sp T.V)) [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre P.D.toPre n) (pA : IsPowPolAV A' P.A n) (pG : IsPowGrp G' C.I.G.G n) (U' : Unif (maximalIdeal T.V) D' A' G') (PU : UnifPowOf3 pD pA pG U' P.U) [Module (𝓞 E) D'.toPre.X] (oD' : D'.toPre.OAct (𝓞 E)), (∀ (a : 𝓞 E) (x : D'.toPre.X) (i : Fin n), pD.xe (a • x) i = a • pD.xe x i) → (∀ (a : 𝓞 E) (i : Fin n), oD'.onB.act a ≫ pD.pw.pr i = pD.pw.pr i ≫ P.oD.onB.act a) → ∀ (α : 𝓞 E), α * star α = ((l.M : ℕ) : 𝓞 E) → l.Mb = Ideal.span {star α} → ∀ (θ : Fam D'.toPre F 1) (θα : Fam D'.toPre F (1 * l.M)), NuGe D' (sumQ pD.xe Q) F v 1 θ 0 → ThFrame D' ϖ F θ → PullAl D' F oD' α 1 l.M θ θα → ∀ (p : QkPt D'.toPre F (1 * l.M)) (w : LB.Gen (LB.LinComb D'.toPre.P.L (DegPre.lineφ D'.toPre F p.g.b) (DegPre.lineε (1 * l.M)))) (ζ : F) (x : TFK (R := T.V) F ⟶ A'.A) (t₀ t : Fam D'.toPre F (1 * l.M)) (σ' : U'.toUnifPre.SecGF F (1 * l.M)) (h : PS F n (chD C.ch)), w.IsGen → ζ ≠ 0 → FinOrd D' F (1 * l.M) p w ζ → QkToAkU U'.toUnifPre F (1 * l.M) p x → (∀ k, x ≫ pA.pr k ≫ P.oA.act (star α) = 1) → PhiRel D'.toPre F (1 * l.M) p w θα t₀ → Fam.IsSmul D'.toPre F ζ t₀ t → U'.toUnifPre.ExpandsG F (1 * l.M) σ' t → IsGermN P C.xT C.actT C.eT C.wPT pG PU.toUnifPowOf F (1 * l.M) σ' h → ∀ (a : (E →+* ℂ) × ℕ → ℕ), ∀ Ppol ∈ harmA (Dw := Dw) c a n,
 letI := io.toAlgebra
 ∃ f ∈ thGen Xo c nab a n, ∃ e : F, 0 ≤ v e ∧ nabValN C.ch.B F (MvPowerSeries.map (algebraMap T.Fr F) C.ch.h) H.w0 (1 * l.M) h (fun ℓ : LtN Dw n => ℓ.2.2) (fun (ℓ : LtN Dw n) i => algebraMap T.Fr F (C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩ i)) (MvPolynomial.map ((algebraMap T.Fr F).comp io) Ppol) = e * (∏ τ : E →+* ℂ, algebraMap T.Fr F (io (embK c τ α)) ^ (∑ i : Fin (Dw.mult τ), a (τ, i))) * algebraMap T.Fr F (evI y f) := by
  intro E _ _ _ H Dw l Xo c nab hN hT T io y C hTr P hTor hAlg ϖ hϖ Q hQ F _ _ _ _ _ _ v hv n D' A' G' _ _ pD pA pG U' PU _ oD' hxe hoD α hα hMb θ θα _hNu hTh hPull p w ζ x t₀ t σ' h hw hζ hFin hQk hx hPhi hSm hExp hGerm a Ppol hPpol
  obtain ⟨xx, u, hu, hval⟩ := GlobalTheory.PtTie.harmonicValue_translate E H Dw l Xo c nab hN T io y C hTr P hTor hAlg ϖ hϖ Q hQ F v hv n D' A' G' pD pA pG U' PU oD' hxe hoD α l.M rfl hα hMb θ θα hTh hPull p w ζ x t₀ t (1 * l.M) rfl σ' h hw hζ hFin hQk hPhi hSm hExp hGerm hx
  unfold ThValTot at hT
  classical
  let f : Rul Xo c := fun p yy => (hT p.R yy a n xx Ppol hPpol).exists.choose
  have hrule : IsThRule Xo c nab xx Ppol f := by
    unfold IsThRule
    intro p yy
    exact (hT p.R yy a n xx Ppol hPpol).exists.choose_spec
  have hmem : f ∈ thGen Xo c nab a n := by
    simp only [thGen.eq_1, Set.mem_setOf_eq]
    exact ⟨xx, Ppol, hPpol, hrule⟩
  refine ⟨f, hmem, u, le_of_eq hu.symm, ?_⟩
  rw [hval a Ppol hPpol f hrule]
  simp only [GlobalTheory.PtTie.nrm, map_mul, map_prod, map_pow]
  ring
end GlobalTheory
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open IsDedekindDomain
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.value_translate_pullback_eq_generator' : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l),
 letI := H.starRing
 ∀ (nab : NabV Xo c), IsNab Xo c nab → ThValTot Xo c nab → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ (P : PELUnif (maximalIdeal T.V) C.I.G), P.TorsionIso → y.IsAlg → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [CharZero F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (n : ℕ) (D' : DegData T.V (maximalIdeal T.V)) (A' : PolAV (Spec (CommRingCat.of T.Fr))) (G' : Over (Sp T.V)) [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre P.D.toPre n) (pA : IsPowPolAV A' P.A n) (pG : IsPowGrp G' C.I.G.G n) (U' : Unif (maximalIdeal T.V) D' A' G') (PU : UnifPowOf3 pD pA pG U' P.U) [Module (𝓞 E) D'.toPre.X] (oD' : D'.toPre.OAct (𝓞 E)), (∀ (a : 𝓞 E) (x : D'.toPre.X) (i : Fin n), pD.xe (a • x) i = a • pD.xe x i) → (∀ (a : 𝓞 E) (i : Fin n), oD'.onB.act a ≫ pD.pw.pr i = pD.pw.pr i ≫ P.oD.onB.act a) → ∀ (α : 𝓞 E), α * star α = ((l.M : ℕ) : 𝓞 E) → l.Mb = Ideal.span {star α} → ∀ (θ : Fam D'.toPre F 1) (θα : Fam D'.toPre F (1 * l.M)), NuGe D' (sumQ pD.xe Q) F v 1 θ 0 → ThFrame D' ϖ F θ → PullAl D' F oD' α 1 l.M θ θα → ∀ (p : QkPt D'.toPre F (1 * l.M)) (w : LB.Gen (LB.LinComb D'.toPre.P.L (DegPre.lineφ D'.toPre F p.g.b) (DegPre.lineε (1 * l.M)))) (ζ : F) (x : TFK (R := T.V) F ⟶ A'.A) (t₀ t : Fam D'.toPre F (1 * l.M)) (σ' : U'.toUnifPre.SecGF F (1 * l.M)) (h : PS F n (chD C.ch)), w.IsGen → ζ ≠ 0 → FinOrd D' F (1 * l.M) p w ζ → QkToAkU U'.toUnifPre F (1 * l.M) p x → (∀ k, x ≫ pA.pr k ≫ P.oA.act (star α) = 1) → PhiRel D'.toPre F (1 * l.M) p w θα t₀ → Fam.IsSmul D'.toPre F ζ t₀ t → U'.toUnifPre.ExpandsG F (1 * l.M) σ' t → IsGermN P C.xT C.actT C.eT C.wPT pG PU.toUnifPowOf F (1 * l.M) σ' h → ∀ (a : (E →+* ℂ) × ℕ → ℕ), ∀ Ppol ∈ harmA (Dw := Dw) c a n,
 letI := io.toAlgebra
 ∃ f ∈ thGen Xo c nab a n, ∃ e : F, 0 ≤ v e ∧ nabValN C.ch.B F (MvPowerSeries.map (algebraMap T.Fr F) C.ch.h) H.w0 (1 * l.M) h (fun ℓ : LtN Dw n => ℓ.2.2) (fun (ℓ : LtN Dw n) i => algebraMap T.Fr F (C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩ i)) (MvPolynomial.map ((algebraMap T.Fr F).comp io) Ppol) = e * (∏ τ : E →+* ℂ, algebraMap T.Fr F (io (embK c τ α)) ^ (∑ i : Fin (Dw.mult τ), a (τ, i))) * algebraMap T.Fr F (evI y f) := by
  first | exact @GlobalTheory.value_translate_pullback_eq_generator | exact GlobalTheory.value_translate_pullback_eq_generator | (intros; apply GlobalTheory.value_translate_pullback_eq_generator <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open IsDedekindDomain
namespace GlobalTheory.LevelPrimePoint
theorem least_value_le : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.HTFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l),
 letI := H.starRing
 ∀ (nab : NabV Xo c), IsNab Xo c nab → ThValTot Xo c nab → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ (P : PELUnif (maximalIdeal T.V) C.I.G), P.TorsionIso → y.IsAlg → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (Φ M0 : ℝ) (r : ℕ) (b : Module.Basis (Fin r) ℤ P.D.toPre.X), 0 ≤ Φ → (∀ j, (Q (b j) : ℝ) ≤ Φ) → (∀ j z, |((Q (b j + z) - Q (b j) - Q z : ℤ) : ℝ)| ≤ M0 * Q z) → ∀ (g g' : ℕ), g.Prime → g'.Prime → g ≠ g' → l.M = g' * g → ∀ (π π' : 𝓞 E), π * star π = (g : 𝓞 E) → π' * star π' = (g' : 𝓞 E) → l.Mb = Ideal.span {π * π'} → (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(g : 𝓞 E)})).card = Module.finrank ℚ E → (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(g : 𝓞 E)})).Nodup → ¬ IsUnit ((g : ℕ) : T.V) → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n e : ℕ), (∀ τ, Antitone fun i => a (τ, i)) → 2 * (Dw.p + Dw.q) ≤ n → 1 ≤ n → 0 < e → DF Dw a < g - 1 → 4 * DF Dw a + 4 ≤ g' → (DF Dw a : ℝ) * M0 < g' → (⨅ f ∈ thGen Xo c nab a n, nval T.V e (evI y f)) + nval T.V e (∏ τ : E →+* ℂ, (io (embK c τ (star π * star π'))) ^ (∑ i : Fin (Dw.mult τ), a (τ, i))) ≤ ((((vV T.V ((g : ℕ) : T.Fr) : ℤ) : ℝ) * DF Dw a / (g - 1) + (Dw.p + Dw.q : ℕ) * r * Φ / (4 * g') + 2 * (DF Dw a : ℝ) ^ 2 * Φ / g') / e : ℝ) := by
  intro hHT E _ _ _ H Dw l Xo c
  letI := H.starRing
  intro nab hnab hTot T io y C hTr P hP hy ϖ hϖ Q hQ Φ M0 r b hΦ hb hM0 g g' hg hg' hgg hM π π' hπ hπ' hMb hcard hnd hnu
    a n e ha hn hn1 he hD1 hD2 hD3
  classical
  have hodd : Odd (g' * g) := hM ▸ l.odd
  have hog : Odd g := (Nat.odd_mul.1 hodd).2
  have hog' : Odd g' := (Nat.odd_mul.1 hodd).1
  obtain ⟨u, u', huu⟩ : ∃ u u' : 𝓞 E, u * (π * π') + u' * (star π * star π') = 1 := by
    have h := l.coprime
    rw [hMb, Ideal.map_span, Set.image_singleton, ← Ideal.span_insert, Ideal.eq_top_iff_one,
      Ideal.mem_span_pair] at h
    obtain ⟨u, u', h⟩ := h
    refine ⟨u, u', ?_⟩
    rw [map_mul] at h
    exact h
  have hc : ∃ u u' : 𝓞 E, u * π + u' * star π = 1 :=
    ⟨u * π', u' * star π', by rw [← huu]; ring⟩
  have hc' : ∃ u u' : 𝓞 E, u * π' + u' * star π' = 1 :=
    ⟨u * π, u' * star π, by rw [← huu]; ring⟩
  haveI : CharZero T.Fr := inferInstance
  obtain ⟨F, _, _, _, _, _, _, v, hv, O, _, _, _, _, hO1, hO2, hO3⟩ := GlobalTheory.T.exists_algClosed_valuedField_over_completeDVR T ϖ hϖ inferInstance
  obtain ⟨I⟩ := GlobalTheory.T.nonempty_tateIsometry_integralFramedPoint_chart E H Dw l Xo c T io y C P F
  obtain ⟨n₂, rfl⟩ : ∃ n₂, n = (Dw.p + Dw.q) + n₂ := ⟨n - (Dw.p + Dw.q), by omega⟩
  obtain ⟨D', A', G', _, _, pD, pA, pG, U', PU, _, oD', hx1, hx2, -⟩ :=
    (GlobalTheory.T.exists_productData_copies_trivialisation_valuation E H Dw l Xo c T io y C P ϖ hϖ).2 ((Dw.p + Dw.q) + n₂)
  have hmult : ∀ τ, Dw.mult τ ≤ Dw.p + Dw.q := fun τ => by unfold Datum.mult; split_ifs <;> omega
  have hmult2 : ∀ τ, Dw.mult τ ≤ n₂ := fun τ => (hmult τ).trans (by omega)
  have hg0 : ((g : ℕ) : T.Fr) ≠ 0 := Nat.cast_ne_zero.2 hg.ne_zero
  have hρg : v ((g : ℕ) : F) = (((vV T.V ((g : ℕ) : T.Fr) : ℤ) : ℚ) : WithTop ℚ) := by
    rw [← val_eq_vV T ϖ hϖ F v hv _ hg0, map_natCast (algebraMap T.Fr F)]
  have hgpos : 0 < v ((g : ℕ) : F) := by
    obtain ⟨d, hd⟩ : ϖ ∣ ((g : ℕ) : T.V) := by
      rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq]
      exact hnu
    have h1 : v (algebraMap T.Fr F (algebraMap T.V T.Fr ϖ)) = (((1 : ℤ) : ℚ) : WithTop ℚ) :=
      hv _ 1 ⟨1, by simp⟩
    have h2 : 0 ≤ v (algebraMap T.V F d) := (hO2 _).2 ⟨algebraMap T.V O d, (IsScalarTower.algebraMap_apply _ _ _ _).symm⟩
    rw [← map_natCast (algebraMap T.V F), hd, map_mul, v.map_mul, IsScalarTower.algebraMap_apply T.V T.Fr F ϖ, h1]
    exact lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_right h2)
  let φ : (E →+* ℂ) → 𝓞 E →+* F := fun τ => ((algebraMap T.Fr F).comp io).comp (embK c τ)
  have hconj : ∀ τ, embK c (ComplexEmbedding.conjugate τ) (star π) = embK c τ π := by
    intro τ
    apply Subtype.ext
    rw [embK_coe, embK_coe]
    change starRingEnd ℂ (τ ((H.bar π : 𝓞 E) : E)) = _
    rw [H.bar_eq, IsCMField.complexEmbedding_complexConj, Complex.conj_conj]
  have htyp : ∀ τ, (0 < v (algebraMap T.Fr F (io (embK c τ (star π))))) ↔
      ¬ (0 < v (algebraMap T.Fr F (io (embK c (ComplexEmbedding.conjugate τ) (star π))))) := by
    intro τ
    rw [hconj]
    change 0 < v (φ τ (star π)) ↔ ¬ 0 < v (φ τ π)
    constructor
    · intro h1 h2
      obtain ⟨w, w', hw⟩ := hc
      have h3 : 0 < v (φ τ (w * π + w' * star π)) := by
        rw [map_add (φ τ), map_mul (φ τ), map_mul (φ τ)]
        refine lt_of_lt_of_le (lt_min ?_ ?_) (v.map_add _ _) <;> rw [v.map_mul]
        · exact lt_of_lt_of_le h2 (le_add_of_nonneg_left (val_nonneg_of_ringOfIntegers E F v _ _))
        · exact lt_of_lt_of_le h1 (le_add_of_nonneg_left (val_nonneg_of_ringOfIntegers E F v _ _))
      rw [hw, map_one (φ τ), v.map_one] at h3
      exact lt_irrefl _ h3
    · intro h2
      by_contra h1
      have h3 : v (φ τ (π * star π)) ≤ 0 := by
        rw [map_mul (φ τ), v.map_mul]
        exact add_nonpos (not_lt.1 h2) (not_lt.1 h1)
      rw [hπ, map_natCast (φ τ)] at h3
      exact not_lt.2 h3 hgpos
  obtain ⟨m, hm, hdeg, Ppol, hPpol, hmap⟩ := exists_minor_harm E H Dw l c _ htyp a ha (Dw.p + Dw.q) n₂ hmult hmult2
  obtain ⟨s, s₂, p, w, ζ, x, t₀, t, σ', h, ρ, b1, b2, b3, b4, b5, b6, b7, b8, b9, hval, hρ⟩ :=
    GlobalTheory.T.depthBelowOne_of_hodgeTate_chart_form hHT E H Dw l Xo c (fun _ => rfl) T io y hy C hTr P hP ϖ hϖ Q hQ g g' hg hg' hgg hog hog' π π' hπ hπ'
      hc hc' hcard hnd hnu F v hv O hO1 hO2 (hO3 g hg.ne_zero hnu) I Φ M0 r b hΦ hb hM0 (Dw.p + Dw.q) n₂ hn1
      D' A' G' pD pA pG U' PU oD' hx1 hx2 m
      (fun τ s h => ⟨(hm τ s h).1, (hm τ s h).2, by
        split_ifs
        · exact (hm τ s h).2.trans (hmult τ)
        · exact (hm τ s h).2.trans (hmult2 τ)⟩)
      (hdeg ▸ hD1) (hdeg ▸ hD2) (hdeg ▸ hD3) _ hρg
  obtain ⟨θ, θα, k, aa, hh, c1, c2, c3, haa, hsum, hi⟩ :=
    GlobalTheory.T.pointStatements_on_copies_hold.2.1 E H Dw l Xo c T io y C hTr P hP hy ϖ hϖ Q hQ g g' hg hg' hgg hog hog' π π' hπ hπ' hc hc' hnu
      F v hv I _ D' A' G' pD pA pG U' PU oD' hx1 hx2 s s₂ p w ζ x t₀ t σ' h ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  letI := io.toAlgebra
  rw [← hmap F ((algebraMap T.Fr F).comp io), hsum,
    (nabJet _ _ _ C.ch.B F _ H.w0 (g' * g) _ _ _ _).2.1] at hval
  obtain ⟨i, hile⟩ := exists_val_le v _ _ haa ρ hval
  obtain ⟨p₂, w₂, ζ₂, x₂, r₀, r₂, σ₂, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hi i
  obtain ⟨σ₃, d8', d9'⟩ := exists_sec_cast C P F pG PU (_root_.one_mul (g' * g)) r₂ σ₂ (hh i) d8 d9
  have hα : (star π * star π') * star (star π * star π') = ((l.M : ℕ) : 𝓞 E) := by
    rw [star_mul, star_star, star_star, hM, Nat.cast_mul, ← hπ, ← hπ']; ring
  have hMb' : l.Mb = Ideal.span {star (star π * star π')} := by
    rw [star_mul, star_star, star_star, hMb, mul_comm]
  have key := GlobalTheory.T.value_translate_pullback_eq_generator' E H Dw l Xo c nab hnab hTot T io y C hTr P hP hy ϖ hϖ Q hQ F v hv _ D' A' G' pD pA pG U' PU
    oD' hx1 hx2 (star π * star π') hα hMb' θ
  rw [hM] at key
  obtain ⟨f, hf, ee, hee, heq⟩ := key θα c1 c2 c3 p₂ w₂ ζ₂ x₂ r₀ r₂ σ₃ (hh i) d3 d4 d5 d1 d2 d6 d7 d8' d9' a Ppol hPpol
  rw [_root_.one_mul] at heq
  rw [heq] at hile
  simp only [← map_pow, ← map_prod] at hile
  refine le_trans (add_le_add (iInf₂_le f hf) le_rfl) (nval_add_le T ϖ hϖ F v hv ee hee _ _ ρ ?_ _ ?_ e)
  · convert hile using 4
    simp only [map_prod, map_pow]
  · rw [hdeg] at hρ
    exact_mod_cast hρ
end GlobalTheory.LevelPrimePoint
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open IsDedekindDomain
set_option maxHeartbeats 1000000
theorem solution : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.HTFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l),
 letI := H.starRing
 ∀ (nab : NabV Xo c), IsNab Xo c nab → ThValTot Xo c nab → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ (P : PELUnif (maximalIdeal T.V) C.I.G), P.TorsionIso → y.IsAlg → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (Φ M0 : ℝ) (r : ℕ) (b : Module.Basis (Fin r) ℤ P.D.toPre.X), 0 ≤ Φ → (∀ j, (Q (b j) : ℝ) ≤ Φ) → (∀ j z, |((Q (b j + z) - Q (b j) - Q z : ℤ) : ℝ)| ≤ M0 * Q z) → ∀ (g g' : ℕ), g.Prime → g'.Prime → g ≠ g' → l.M = g' * g → ∀ (π π' : 𝓞 E), π * star π = (g : 𝓞 E) → π' * star π' = (g' : 𝓞 E) → l.Mb = Ideal.span {π * π'} → (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(g : 𝓞 E)})).card = Module.finrank ℚ E → (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(g : 𝓞 E)})).Nodup → ¬ IsUnit ((g : ℕ) : T.V) → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n e : ℕ), (∀ τ, Antitone fun i => a (τ, i)) → 2 * (Dw.p + Dw.q) ≤ n → 1 ≤ n → 0 < e → DF Dw a < g - 1 → 4 * DF Dw a + 4 ≤ g' → (DF Dw a : ℝ) * M0 < g' → (⨅ f ∈ thGen Xo c nab a n, nval T.V e (evI y f)) + nval T.V e (∏ τ : E →+* ℂ, (io (embK c τ (star π * star π'))) ^ (∑ i : Fin (Dw.mult τ), a (τ, i))) ≤ ((((vV T.V ((g : ℕ) : T.Fr) : ℤ) : ℝ) * DF Dw a / (g - 1) + (Dw.p + Dw.q : ℕ) * r * Φ / (4 * g') + 2 * (DF Dw a : ℝ) ^ 2 * Φ / g') / e : ℝ) := by
  first | exact @GlobalTheory.LevelPrimePoint.least_value_le | exact GlobalTheory.LevelPrimePoint.least_value_le | (intros; apply GlobalTheory.LevelPrimePoint.least_value_le <;> assumption)
