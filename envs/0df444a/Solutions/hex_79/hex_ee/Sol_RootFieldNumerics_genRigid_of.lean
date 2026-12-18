-- Prove2me | solution 1 for RootFieldNumerics.genRigid_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:30:31.724221+00:00
-- url     : https://prove2.me/submissions/7f9c8aab-b80b-45ad-9d66-a6f0c6f7dbb4

import Definitions.hex_99.hex_f8.Def_Development_WeilBound_CoreStatements_FlagImmersions_MemFlagOfRel
import Definitions.hex_7c.hex_3e.Def_Development_WeilBound_CoreStatements_FlagImmersions_OfForall
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_24.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFrames
import Definitions.hex_99.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointLatticeDataStatement
import Definitions.hex_2a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspCorrespondenceBoundStatement
import Definitions.hex_c1.hex_ed.Def_Development_WeilBound_CoreStatements_FlagImmersions_GenRigidOf
import Theorems.hex_87.hex_7a.Thm_RootFieldNumerics_Rig_side
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_50.hex_ce.Thm_GlobalTheory_Cartier_IsDivOfForm_unique
import Theorems.hex_cd.hex_b8.Thm_GlobalTheory_Cartier_Presents_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_47.hex_b6.Thm_GlobalTheory_Chow_IsBlockHomogeneous_unique
import Theorems.hex_26.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_EqvBy_symm
import Theorems.hex_ca.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_EqvBy_trans
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_e9.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_BdryModel_tan_iff
import Theorems.hex_50.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigVb_lat_isVB_of_smooth
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_20.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SameVec_unique
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_ae.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_isTanAt
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_cf.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_exists_valAt_iff
import Theorems.hex_33.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_tan_iff
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_ValAt_unique
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_6f.hex_37.Thm_GlobalTheory_EndCalc_Rep_unique
import Theorems.hex_04.hex_1d.Thm_GlobalTheory_Ex_OneGen_ThG_unique
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_FrameCmp_Ind_unique
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_eb.hex_b7.Thm_GlobalTheory_FrameGen_Rel_unique
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_FrameGen_TraitBasis_unique
import Theorems.hex_11.hex_13.Thm_GlobalTheory_FrameGen_exists_rel
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_c8.hex_6d.Thm_GlobalTheory_HeckeTate_IsPart_unique
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_32.hex_79.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LogarithmicDifferentialCharacter_HasPeriod_unique
import Theorems.hex_13.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_Presents_unique
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_66.Thm_GlobalTheory_MapToProj_Propor_unique
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_bc.hex_b4.Thm_GlobalTheory_PerfectPairing_Val_unique
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_95.hex_9f.Thm_GlobalTheory_Published_SemiAbelianHomExtension_generic
import Theorems.hex_5f.hex_87.Thm_GlobalTheory_QBox_SV_unique
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_30.hex_29.Thm_GlobalTheory_SS_ArcInf_Red_unique
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_15.hex_b9.Thm_GlobalTheory_SS_GI_Via_unique
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_34.hex_a9.Thm_GlobalTheory_SS_WtRat_exists_rel
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_65.hex_d8.Thm_GlobalTheory_SecGlue_exists_rel
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_SecTwist_exists_rel
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a8.hex_7c.Thm_GlobalTheory_SmoothLocusAdd_IsSumAt_unique
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_Specialise_Specializes_unique
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_TUniq_Compat_unique
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_bb.hex_98.Thm_GlobalTheory_ThetaAffineGlue_unique
import Theorems.hex_30.hex_ba.Thm_GlobalTheory_ThetaFn_HasAnConst_unique
import Theorems.hex_54.hex_65.Thm_GlobalTheory_ThetaFn_IsPullConst_unique
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaReal_UnivBasis_unique
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_ThetaTranslate_ActVal_unique
import Theorems.hex_9a.hex_69.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_unique
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_ThetaUnit_IsPullTerm_unique
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_12.hex_9a.Thm_GlobalTheory_TripleGlue_DensePart_generic
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_f4.hex_07.Thm_GlobalTheory_UU_RedOnto_Coords_unique
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_63.hex_97.Thm_GlobalTheory_UnivBasisMove_exists_rel
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_WeierstrassCurve_IsAddLawHom_unique
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_96.hex_0e.Thm_GlobalTheory_ZH_PowSec_GV_unique
import Theorems.hex_a8.hex_e3.Thm_GlobalTheory_ZH_PowSec_Ratio_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_ZH_SecValue_ValM_unique
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_ZH_TorusVal_NormIs_unique
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_d0.Thm_GlobalTheory_ZJ_GenericTorus_Rel_unique
import Theorems.hex_ce.hex_59.Thm_GlobalTheory_ZJ_TestNorm_IsLift_centre
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_1d.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_IsLift_unique
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_ac.hex_f3.Thm_GlobalTheory_ZM_UnivProp_TBy_unique
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_69.hex_df.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_InjectiveHolomorphicJacobianNeZero_one_73f3fc6a7a25
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f6.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_iff
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_e8.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_cs
import Theorems.hex_d5.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GV_pull
import Theorems.hex_c5.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_gen
import Theorems.hex_bc.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d2.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_unique
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_81.hex_8a.Thm_RootFieldNumerics_Rig_Ev_all
import Theorems.hex_9a.hex_c8.Thm_RootFieldNumerics_Rig_Ev_and
import Theorems.hex_dd.hex_be.Thm_RootFieldNumerics_Rig_Ev_pull
import Theorems.hex_00.hex_a1.Thm_RootFieldNumerics_Rig_ev_frame
import Theorems.hex_79.hex_cf.Thm_RootFieldNumerics_Rig_ev_mem
import Theorems.hex_3a.hex_f8.Thm_RootFieldNumerics_Rig_ev_point
import Theorems.hex_70.hex_a1.Thm_RootFieldNumerics_Rig_ev_reg
import Theorems.hex_c7.hex_59.Thm_RootFieldNumerics_Rig_exists_rel
import Theorems.hex_93.hex_44.Thm_RootFieldNumerics_Rig_flag_le_of_rel
import Theorems.hex_f9.hex_eb.Thm_RootFieldNumerics_Rig_spec_f
import Theorems.hex_c8.hex_04.Thm_RootFieldNumerics_Rig_tri_unique
import Theorems.hex_db.hex_1c.Thm_RootFieldNumerics_Rig_v_of_reg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp RootFieldNumerics.Rig
namespace RootFieldNumerics
theorem _root_.solution : FrameVals → GenRigid := by
  intro hF hG E _ _ _ H D l Xo c Y Ω _ K _ J _ y 𝔐 Fl hD hdeg
  letI := 𝔐.fn.toAlgebra
  obtain ⟨cs, u, hc, -, hji, -, h1, h0, hflag, -, -, hfin⟩ := Fl.generic
  rw [hdeg, IntermediateField.finrank_eq_one_iff_eq_top] at hfin
  have hξ := 𝔐.tie.gen
  have P1 := ev_point 𝔐 _ hfin
  have P2 := Ev.all fun s => ev_frame hξ (𝔐.vb s) (hji s) fun i =>
    (Fl.V₀_mem s _).1 ((hc s).2 ▸ Submodule.subset_span ⟨i, rfl⟩)
  have P3 := Ev.all fun q : Σ s, Fin (labelRk D s) × Fin (labelRk D s) => ev_reg hξ (u q.1 q.2.1 q.2.2)
  have P4 := Ev.pull 𝔐 (Ev.all fun q : Σ s, Fin (labelRk D s) =>
    ev_mem 𝔐.gen₀ (Flat.EigVb.lat_isVB_of_smooth Y.t.semi.smooth Fl.M₀) (e := cs q.1 q.2) trivial)
  obtain ⟨U, hU, hP⟩ := P1.and (P2.and (P3.and P4))
  obtain ⟨Q1, Q2, Q3, U₀, Q4, hU₀⟩ := hP U le_rfl
  refine ⟨U, hU, ?_⟩
  intro b z z' p v v' w w' g Λ _ _ R x x' hb hz hz' hi hi' hf hf' hp hp' hv hv' hw hw' hR hx
  obtain ⟨V, _, _, ⟨Mp⟩⟩ := lieModel_exists Y.X Y.t.G ℂ p
  have htan : ∀ {z : Sp ℂ ⟶ 𝔐.X} (_ : z ≫ 𝔐.f = p) (v : epsAt z ⟶ 𝔐.t.G) (w : epsAt p ⟶ Y.t.G), IsTanAt 𝔐.t.G z v →
      v.left ≫ 𝔐.m.φ = w.left → ∃ e, Mp.pt e = w := by
    intro z hp v w ht e
    subst hp
    have e' : LieMove.pushEps 𝔐.m.cart v = w := Over.OverMorphism.ext e
    exact Mp.onto _ (e' ▸ (LieMove.tan_iff 𝔐.m.cart v).1 ht)
  choose ω hω using fun a => htan hp (v a) (w a) (hv a).isTanAt (hw a)
  choose ω' hω' using fun a => htan hp' (v' a) (w' a) (hv' a).isTanAt (hw' a)
  have hα : ∀ q : Σ s, Fin (labelRk D s), ∃ e, Fl.M₀.ValAt p (cs q.1 q.2) (Mp.pt e) := fun q => by
    subst hp
    obtain ⟨w₀, hw₀⟩ := (Fl.M₀.exists_valAt_iff (z ≫ 𝔐.f) (cs q.1 q.2)).2
      ⟨spec_f 𝔐 z, Q4 q ⟨_, spec_f 𝔐 z⟩ (hU₀ _ hz)⟩
    obtain ⟨e, rfl⟩ := Mp.onto _ hw₀.isTanAt
    exact ⟨e, hw₀⟩
  choose α hα using hα
  choose uz huz using fun s i k => v_of_reg (𝔐.all (centre z)) (Q3 ⟨s, i, k⟩ ⟨_, 𝔐.all _⟩ hz)
  choose uz' huz' using fun s i k => v_of_reg (𝔐.all (centre z')) (Q3 ⟨s, i, k⟩ ⟨_, 𝔐.all _⟩ hz')
  obtain ⟨Rel, r1, -, r3⟩ := exists_rel hR Mp
  have hone : ∀ {z : Sp ℂ ⟶ 𝔐.X} {a : Ω} {r : ℂ}, ValAt 𝔐.ξ z a r → a = 1 → r = 1 := fun h e =>
    CxVal.unique (e ▸ h) (CxVal.one (𝔐.all _))
  have hzero : ∀ {z : Sp ℂ ⟶ 𝔐.X} {a : Ω} {r : ℂ}, ValAt 𝔐.ξ z a r → a = 0 → r = 0 := fun h e =>
    CxVal.unique (e ▸ h) ⟨𝔐.all _, 0, map_zero _, map_zero _⟩
  have key : ∀ s, uz s = uz' s := fun s => by
    obtain ⟨i1, m1⟩ := side hF hG hD Fl s hp hi Mp (fun i => hα ⟨s, i⟩) (Q2 s ⟨_, 𝔐.all _⟩ hz) (hf s) (fun i => hv ⟨s, i⟩)
      (ω := fun i => ω ⟨s, i⟩) (fun i => by rw [hω]; exact hw _) (huz s) fun k => (hb s k).trans (hflag s k)
    obtain ⟨-, m2⟩ := side hF hG hD Fl s hp' hi' Mp (fun i => hα ⟨s, i⟩) (Q2 s ⟨_, 𝔐.all _⟩ hz') (hf' s) (fun i => hv' ⟨s, i⟩)
      (ω := fun i => ω' ⟨s, i⟩) (fun i => by rw [hω']; exact hw' _) (huz' s) fun k => (hb s k).trans (hflag s k)
    refine tri_unique i1 (fun k => hone (huz s k k) (h1 s k)) (fun i k h => hzero (huz s i k) (h0 s i k h))
      (fun k => hone (huz' s k k) (h1 s k)) (fun i k h => hzero (huz' s i k) (h0 s i k h)) m1 fun k => ?_
    exact flag_le_of_rel r3 (fun i => r1 (.inl ⟨s, i⟩) _ (hω _).symm) (fun i => r1 (.inr ⟨s, i⟩) _ (hω' _).symm)
      (hx s _) (m2 k)
  refine Q1 z z' hz hz' (hp.trans hp'.symm) ?_
  rintro _ ⟨⟨s, i, k⟩, rfl⟩
  exact ⟨_, huz s i k, key s ▸ huz' s i k⟩
end RootFieldNumerics
