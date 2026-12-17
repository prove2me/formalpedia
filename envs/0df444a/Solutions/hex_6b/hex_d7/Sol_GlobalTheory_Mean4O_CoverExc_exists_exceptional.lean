-- Prove2me | solution 1 for GlobalTheory.Mean4O.CoverExc.exists_exceptional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:35:36.834332+00:00
-- url     : https://prove2.me/submissions/28d301fa-fa30-4243-ad9b-5eee23a52ec6

import Mathlib
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Definitions.hex_79.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeImageComplPtsIn
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFibreEmbeddingsCard
import Definitions.hex_0d.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAffineNeighbourhoodExists
import Definitions.hex_52.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralMultipleExtension
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_7f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedNullSetCharts
import Theorems.hex_cd.hex_bc.Thm_GlobalTheory_Mean4O_CoverExc_apply_genericPoint
import Theorems.hex_fa.hex_fa.Thm_GlobalTheory_Mean4O_CoverExc_exists_etale_model
import Theorems.hex_63.hex_1a.Thm_GlobalTheory_Mean4O_CoverExc_etale_app
import Theorems.hex_4a.hex_4c.Thm_GlobalTheory_Mean4O_CoverExc_encard_fibre
import Theorems.hex_8e.hex_bb.Thm_GlobalTheory_Mean4O_CoverExc_etale_res
import Theorems.hex_01.hex_5e.Thm_GlobalTheory_Mean4O_CoverExc_exists_chart
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_7e.hex_76.Thm_GlobalTheory_AbelianLocusNormalisation_isProper_of_isProjOver
import Theorems.hex_18.hex_08.Thm_GlobalTheory_AbelianProjective_eq_genericPoint
import Theorems.hex_7a.hex_b7.Thm_GlobalTheory_AlgChart_exists_etale_coords
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_0e.hex_d5.Thm_GlobalTheory_CommonModel_isProper_of_isProjOver
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_21.hex_57.Thm_GlobalTheory_FiniteEndFlat_apply_genericPoint
import Theorems.hex_39.hex_dc.Thm_GlobalTheory_FlagTan_exists_chart
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_50.hex_89.Thm_GlobalTheory_GenFiniteEtale_eq_genericPoint
import Theorems.hex_74.hex_aa.Thm_GlobalTheory_GenFiniteEtale_exists_finite_etale_of_isProper
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_ae.hex_62.Thm_GlobalTheory_HolHom_valR_comp
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_1e.hex_a2.Thm_GlobalTheory_IsGenericPointHom_range_eq
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_a0.hex_a2.Thm_GlobalTheory_Mean4O_CoverHt_isPreimmersion_j
import Theorems.hex_dc.hex_bd.Thm_GlobalTheory_Mean4O_CoverInt_mem_tChart_source
import Theorems.hex_b5.hex_4d.Thm_GlobalTheory_Mean4O_CoverInt_volume_image_compl_ptsIn
import Theorems.hex_68.hex_49.Thm_GlobalTheory_Mean4O_Cover_deg_pos
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_aa.hex_bc.Thm_GlobalTheory_OntoFinite_eq_genericPoint
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_62.hex_5a.Thm_GlobalTheory_ProjVar_Var_ample_deg_pos
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_4a.hex_7a.Thm_GlobalTheory_RegCover_deg_pos
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_ad.hex_b0.Thm_GlobalTheory_SchemeWords_isProper_of_isProjOver
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_a1.hex_4c.Thm_GlobalTheory_ShFam_EigLoc_exists_chart
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_SpreadAb_isProper_of_isProjOver
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_ThetaDescent_isProper_of_isProjOver
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TrueGeo_SmallSec_isPreimmersion_j
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_17.hex_68.Thm_GlobalTheory_ZH_EvCrd_valR_comp
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_02.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_eq
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory GlobalTheory.ChartGlue GlobalTheory.Mean4O.CoverInt
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Points (PtsOver)
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CoverExc
namespace GlobalTheory.Mean4O.CoverExc
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (e : ℕ) (M : Man e) (I : ManIs M Y) (ε : (𝓞 F →+* ℂ) → Fin (M.n + 1)) (π : ∀ σ, CxPts V.p σ → M.X (ε σ)), Y.dim = e → V.IsDown I ε π → ∀ σ, ∃ T : Set (M.X (ε σ)), IsClosed T ∧ (∀ c : AlgChart Y.str (I.ε (ε σ)) e, MeasureTheory.volume ((tChart I c) '' ((tChart I c).source ∩ T)) = 0) ∧ (∀ c : AlgChart V.p σ e, MeasureTheory.volume (c.e '' (c.e.source ∩ π σ ⁻¹' T)) = 0) ∧ (∀ x ∉ T, (π σ ⁻¹' {x}).encard = V.deg) ∧ ∀ z, π σ z ∉ T → ∃ (c : AlgChart Y.str (I.ε (ε σ)) e) (c' : AlgChart V.p σ e), z ∈ c'.e.source ∧ I.pt _ (π σ z) ∈ c.e.source ∧ ∀ w ∈ c'.e.source, I.pt _ (π σ w) ∈ c.e.source → c'.e w = c.e (I.pt _ (π σ w)) := by
  intro F _ _ Y V e M I ε π he hD σ
  subst he
  obtain ⟨hσ, hD⟩ := hD σ
  choose l hl₁ hl₂ using hD
  set τ := I.ε (ε σ) with hτ
  have hg : V.π (genericPoint V.G) = genericPoint Y.X := by
    have h := (genericPoint_spec V.G).image V.π.continuous
    rw [Set.image_univ, V.π.surjective.range_eq, closure_univ] at h
    exact h.eq (genericPoint_spec Y.X)
  have hd : V.π.residueDegree (genericPoint V.G) ≠ 0 := V.deg_pos.ne'
  haveI : IsLocallyNoetherian Y.X := LocallyOfFiniteType.isLocallyNoetherian Y.str
  haveI : CharZero Γ(Y.X, ⊤) := charZero_of_injective_ringHom (algX Y.str ⊤).injective
  obtain ⟨U₁, x₁, hU₁, hg₁, hx₁⟩ := AlgChart.exists_etale_coords (p := Y.str) (D := Y.dim) (genericPoint Y.X)
  obtain ⟨U, hle, hU, hgU, hV, hfin, het, hr⟩ := GenFiniteEtale.exists_finite_etale_of_isProper V.π hg hd U₁ hg₁
  haveI : Nonempty U := ⟨⟨_, hgU⟩⟩
  let x : Fin Y.dim → Γ(Y.X, U) := fun a => resG Y.X hle (x₁ a)
  have hx : (MvPolynomial.eval₂Hom (algX Y.str U) x).Etale := etale_res hU₁ hU hle hx₁
  have hgV : genericPoint V.G ∈ V.π ⁻¹ᵁ U := show V.π (genericPoint V.G) ∈ U from hg ▸ hgU
  haveI := SchemeWords.isProper_of_isProjOver V.ar.isProjOver
  obtain ⟨W, hWle, hW, hgW, x', hx', hxx'⟩ := exists_etale_model V.pb hV hgV _ (etale_app V.π rfl hx het)
  have hgj := apply_genericPoint V.pb
  haveI := CoverHt.isPreimmersion_j V

  let U' : Y.X.Opens := ⟨(V.π '' (V.j ⁻¹ᵁ W : Set V.G)ᶜ)ᶜ,
    (V.π.isClosedMap _ (V.j ⁻¹ᵁ W).isOpen.isClosed_compl).isOpen_compl⟩
  have hU' (y : V.G) (hy : V.π y ∈ U') : V.j y ∈ W := not_not.1 fun h => hy ⟨y, h, rfl⟩
  have hgU' : genericPoint Y.X ∈ U' := by
    rintro ⟨y, hy, h⟩
    obtain rfl := GenFiniteEtale.eq_genericPoint V.π hg hd h
    exact hy (show V.j _ ∈ W from hgj ▸ hgW)
  obtain ⟨W₀, hW₀, hW₀e⟩ := V.j.isEmbedding.isInducing.isOpen_iff.1 (V.π ⁻¹ᵁ (U ⊓ U')).isOpen
  have hW₀' (y : V.G) : V.j y ∈ W₀ ↔ V.π y ∈ U ⊓ U' := Set.ext_iff.1 hW₀e y
  have hpt (z) : (I.pt _ (π σ z)).1 (IsLocalRing.closedPoint ℂ) = V.π (l z (IsLocalRing.closedPoint ℂ)) := by
    rw [← hl₂ z]
    exact Scheme.Hom.comp_apply _ _ _
  have hpt' (z : CxPts V.p σ) : z.1 (IsLocalRing.closedPoint ℂ) = V.j (l z (IsLocalRing.closedPoint ℂ)) := by
    rw [← hl₁ z]
    exact Scheme.Hom.comp_apply _ _ _
  have hs : spMap σ = spMap τ ≫ spMap (algebraMap (𝓞 F) F) := by
    rw [← Spec.map_comp, ← hσ]
    rfl
  refine ⟨I.pt _ ⁻¹' (ptsIn Y.str τ (U ⊓ U'))ᶜ, (isOpen_ptsIn _).isClosed_compl.preimage (I.pt _).continuous,
    fun c => ?_, fun c => ?_, fun y hy => ?_, fun z hz => ?_⟩
  · refine measure_mono_null ?_ (GlobalTheory.Mean4O.CoverInt.volume_image_compl_ptsIn F Y.X Y.str τ τ.injective (fun W hW => (algX Y.str W).injective)
      (U ⊓ U') ⟨hgU, hgU'⟩ _ c)
    rintro _ ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨I.pt _ y, ⟨(mem_tChart_source I c).1 h₁, h₂⟩, rfl⟩
  · have hσi : Function.Injective σ := by
      rw [← hσ]
      exact τ.injective.comp (IsFractionRing.injective (𝓞 F) F)
    have hinj (W : V.X.Opens) (hW : Nonempty W) : Function.Injective (algX V.p W) := by
      obtain ⟨⟨y, hy⟩⟩ := hW
      have hη : genericPoint V.G ∈ V.j ⁻¹ᵁ W :=
        show V.j _ ∈ W from hgj ▸ (genericPoint_specializes y).mem_open W.isOpen hy
      haveI : Nonempty (V.j ⁻¹ᵁ W) := ⟨⟨_, hη⟩⟩
      refine Function.Injective.of_comp (f := (V.j.appLE W _ le_rfl).hom) ?_
      rw [← RingHom.coe_comp, TopForm.appLE_comp_algX V.pb.w, RingHom.coe_comp]
      exact (algX (V.π ≫ Y.str) _).injective.comp (IsFractionRing.injective (𝓞 F) F)
    refine measure_mono_null ?_ (GlobalTheory.Mean4O.CoverInt.volume_image_compl_ptsIn (𝓞 F) V.X V.p σ hσi hinj ⟨W₀, hW₀⟩ ?_ _ c)
    · refine Set.image_mono (Set.inter_subset_inter_right _ fun z hz hz' => hz ?_)
      rw [mem_ptsIn, hpt, ← hW₀', ← hpt']
      exact mem_ptsIn.1 hz'
    · change genericPoint V.X ∈ W₀
      rw [← hgj, hW₀', hg]
      exact ⟨hgU, hgU'⟩
  · have hy' : I.pt _ y ∈ ptsIn Y.str τ U := ptsIn_mono inf_le_left (not_not.1 hy)
    have hc := encard_fibre V.π rfl hU hV hfin het hy'
    rw [hr] at hc
    refine Eq.trans ?_ hc
    refine Set.encard_congr (Equiv.ofBijective (fun z => ⟨⟨l z.1, by rw [← Category.assoc, hl₂]; exact (I.pt _ _).2⟩,
      Subtype.ext ((hl₂ _).trans (by rw [z.2]))⟩) ⟨fun z z' h => ?_, ?_⟩)
    · have h' : l z.1 = l z'.1 := congrArg (fun t => t.1.1) h
      exact Subtype.ext (Subtype.ext (by rw [← hl₁, ← hl₁, h']))
    · rintro ⟨⟨w, hw⟩, hw'⟩
      let z : CxPts V.p σ := ⟨w ≫ V.j, by rw [Category.assoc, V.pb.w, ← Category.assoc, hw, hs]⟩
      have hz : l z = w := (cancel_mono V.j).1 (hl₁ z)
      refine ⟨⟨z, (I.pt _).injective (Subtype.ext ?_)⟩, Subtype.ext (Subtype.ext hz)⟩
      rw [← hl₂, hz]
      exact congrArg Subtype.val hw'
  · have hz' : I.pt _ (π σ z) ∈ ptsIn Y.str τ (U ⊓ U') := not_not.1 hz
    have hzW : z ∈ ptsIn V.p σ W := by
      rw [mem_ptsIn, hpt']
      exact hU' _ (hpt z ▸ (mem_ptsIn.1 hz').2)
    obtain ⟨c, hc, -, hcx⟩ := exists_chart hU x hx (ptsIn_mono inf_le_left hz')
    obtain ⟨c', hc', hs', hcx'⟩ := exists_chart hW x' hx' hzW
    refine ⟨c, c', hc', hc, fun w hw hw' => ?_⟩
    ext a
    have hwW : ⊤ ≤ l w ⁻¹ᵁ V.j ⁻¹ᵁ W := by
      have := hs' hw
      rw [ptsIn, Set.mem_setOf_eq, ← hl₁] at this
      exact this
    rw [hcx' w hw a, hcx _ hw' a, ev, ev, ← hl₁, ← hl₂, Points.valR_comp, Points.valR_comp, hxx']
    exact Points.valR_res _ _ hwW _
end GlobalTheory.Mean4O.CoverExc
