-- Prove2me | solution 1 for GlobalTheory.AmpleModelPos.exists_model_strictPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:36:38.154979+00:00
-- url     : https://prove2.me/submissions/c7afe91f-9903-4030-81fd-e746704d6746

import Mathlib
import Definitions.hex_ce.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullWIsConj
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Definitions.hex_a9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartDirectionalDerivativeRegularCoordinate
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_5b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsArithmeticNefModelOfAmple
import Theorems.hex_82.hex_62.Thm_GlobalTheory_AmpleModelPos_isGenerated_tens
import Theorems.hex_ff.hex_c6.Thm_GlobalTheory_AmpleModelPos_semiPos_pull_fsO1
import Theorems.hex_d6.hex_96.Thm_GlobalTheory_AmpleModelPos_pull_fsO1_ptMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7e.hex_76.Thm_GlobalTheory_AbelianLocusNormalisation_isProper_of_isProjOver
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_d7.hex_5a.Thm_GlobalTheory_AmpleDominates_eventually_isGenerated
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_52.hex_27.Thm_GlobalTheory_Cartier_toPic_apply
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_22.hex_fb.Thm_GlobalTheory_CechPic_cls_tens
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_0e.hex_d5.Thm_GlobalTheory_CommonModel_isProper_of_isProjOver
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_59.hex_84.Thm_GlobalTheory_IntModel_exists_flat_model_two
import Theorems.hex_c6.hex_02.Thm_GlobalTheory_IntModel_exists_presents
import Theorems.hex_ee.hex_e8.Thm_GlobalTheory_IntModel_pull_cls_O1
import Theorems.hex_44.hex_94.Thm_GlobalTheory_IntModel_topologicalKrullDim_eq_succ
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_5b.hex_68.Thm_GlobalTheory_IsGenerated_exists_fin_succ
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_f7.hex_51.Thm_GlobalTheory_PeriodCompare_exists_presents
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_58.hex_69.Thm_GlobalTheory_ProjPos_fubiniStudy_weight_pullback_closed_immersion_strictPos
import Theorems.hex_b5.hex_59.Thm_GlobalTheory_ProjPos_fubiniStudy_weight_pullback_isSmooth
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_c0.hex_9a.Thm_GlobalTheory_ProjSpace_baseChange_str
import Theorems.hex_ec.hex_a8.Thm_GlobalTheory_ProjSpace_lbIso_pull_O1
import Theorems.hex_aa.hex_86.Thm_GlobalTheory_ProjSpace_toProj_baseChange
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_SpreadAb_isProper_of_isProjOver
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_ThetaDescent_isProper_of_isProjOver
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_0b.hex_34.Thm_GlobalTheory_TrueGeo_OfLattice_nefFib_of_isGenerated
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_bc.hex_5f.Thm_GlobalTheory_Weight_SemiPos_tens
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_bf.hex_de.Thm_GlobalTheory_Weight_isCInf_iff_isSmooth
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_9a.hex_60.Thm_GlobalTheory_isGenerated_O1
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_9a.hex_52.Thm_P2M_GlobalTheory_AmpleKaehler_pullW___149fdb49c877
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_02.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_eq
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_24.hex_65.Thm_ReciprocityTheory_L2DbarEstimates_levi_add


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
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.AmpleKaehler
open GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.Points
open GlobalTheory GlobalTheory.AmpleModelPos
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.AmpleModelPos
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (Δ : Y.Dv), Y.ample Δ →
    ∃ (q : ℕ+) (Z : TrueGeo.Model Y) (L : HermLB Z.p) (r : (L.B.pull Z.j).ι → Y.Fnˣ),
      Presents ((q : ℕ) • Δ) (L.B.pull Z.j) r ∧ ArInt.NefFib L ∧
        ∀ σ : F →+* ℂ, (pullW Z L σ).IsSmooth (Y.an σ) ∧ (pullW Z L σ).StrictPos (Y.an σ) := by
  intro F _ _ Y Δ hΔ
  have := CommonModel.isProper_of_isProjOver Y.isProjOver
  obtain ⟨e, he, he1⟩ := ((AmpleDominates.eventually_isGenerated Y.str hΔ Y.isAmple_projective_O_one.isLB).and
    (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨b, sb, hsb⟩ := he.exists_fin_succ
  let α := algebraMap (𝓞 F) F
  let c := Y.str ≫ spMap α
  have hfa : (Y.ι ≫ baseChange Y.N α) ≫ PSpace.str (𝓞 F) Y.N = Y.str ≫ spMap α := by
    rw [Category.assoc, baseChange_str, ← Category.assoc]
    rfl
  obtain ⟨X, π, j, hX, hπ, hfl, H, ⟨ga, ha₁, ha₂⟩, gb, hb₁, hb₂⟩ :=
    IntModel.exists_flat_model_two (O := 𝓞 F) Y.str Y.isProjOver ⟨Y.N, 𝟙 _, inferInstance, Category.id_comp _⟩
      ⟨b, 𝟙 _, inferInstance, Category.id_comp _⟩ hfa (toProj_str c sb hsb)
  have := CommonModel.isProper_of_isProjOver hπ
  have hZ : Flat (spMap (Int.castRingHom (𝓞 F))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (RingHom.flat_algebraMap_iff (R := ℤ) (S := 𝓞 F)).2 inferInstance
  have har : IsArithVar π Y.dim := ⟨inferInstance, inferInstance, hX, hπ, inferInstance,
    IntModel.topologicalKrullDim_eq_succ (RingOfIntegers.not_isField F) H Y.topologicalKrullDim_eq⟩
  let Z : TrueGeo.Model Y := ⟨X, π, har, j, H⟩
  let La : HermLB Z.p := (hermitianTwistingSheaf (𝓞 F) Y.N).pull ga ha₂
  let Lb : HermLB Z.p := (hermitianTwistingSheaf (𝓞 F) b).pull gb hb₂
  let L : HermLB Z.p := La.tens Lb
  let fb := toProj Y.str sb hsb
  have hfb : fb ≫ PSpace.str F b = Y.str := toProj_str _ _ _
  have hb₁' : Z.j ≫ gb = fb ≫ baseChange b α := hb₁.trans (toProj_baseChange α Y.str sb hsb).symm
  have hL : (L.B.pull Z.j).IsLB := LB.isLB_pull L.isLB Z.j
  have ea : pull Z.j (cls La.B La.isLB) = cls Y.O1 (LB.isLB_pull (O1_isLB F Y.N) Y.ι) := by
    have e₀ : cls La.B La.isLB = pull ga (cls _ (O1_isLB (𝓞 F) Y.N)) := cls_pull (O1_isLB (𝓞 F) Y.N) ga La.isLB
    rw [e₀, ← pull_comp, show Z.j ≫ ga = Y.ι ≫ baseChange Y.N α from ha₁,
      pull_comp, ← cls_pull (O1_isLB (𝓞 F) Y.N) _ (LB.isLB_pull (O1_isLB (𝓞 F) Y.N) _),
      (cls_eq_iff _ (O1_isLB F Y.N)).2 (lbIso_pull_O1 Y.N α), cls_pull (O1_isLB F Y.N)]
  have eb : pull Z.j (cls Lb.B Lb.isLB) = cls _ he.isLB := IntModel.pull_cls_O1 Z.j c he.isLB sb hsb gb hb₁ Lb.isLB
  obtain ⟨r, hr⟩ := IntModel.exists_presents (((⟨e, he1⟩ : ℕ+) : ℕ) • Δ) hL (by
    change toPic (e • Δ) = _
    have e₁ : cls L.B L.isLB = cls La.B La.isLB + cls Lb.B Lb.isLB := cls_tens La.isLB Lb.isLB L.isLB
    rw [cls_pull L.isLB Z.j hL, e₁, map_add, ea, eb,
      cls_div (isLB_lbPow (isLB_toLB Δ) e) (LB.isLB_pull (O1_isLB F Y.N) Y.ι), cls_lbPow (isLB_toLB Δ),
      map_nsmul, toPic_apply]
    abel)
  refine ⟨⟨e, he1⟩, Z, L, r, hr, OfLattice.nefFib_of_isGenerated har L
    (isGenerated_tens ((isGenerated_O1 _ _).pull ga) ((isGenerated_O1 _ _).pull gb)), fun σ => ?_⟩
  let ψa := (ProjAn.fsO1 F σ Y.N).pull Y.ι rfl
  let ψb := (ProjAn.fsO1 F σ b).pull fb hfb
  have sa : ψa.IsSmooth (Y.an σ) := ProjPos.fubiniStudy_weight_pullback_isSmooth _ _ _
  have pa : ψa.StrictPos (Y.an σ) := ProjPos.fubiniStudy_weight_pullback_closed_immersion_strictPos _ _ _
  have sb' : ψb.IsSmooth (Y.an σ) := ProjPos.fubiniStudy_weight_pullback_isSmooth _ _ _
  have pb : ψb.SemiPos (Y.an σ) := semiPos_pull_fsO1 _ _ _
  have eq (i : (L.B.pull Z.j).ι) (y : Pts Y σ) :
      (pullW Z L σ).φ i y = ψa.φ (i PUnit.unit).1 y + ψb.φ (i PUnit.unit).2 y := by
    rw [pullW_φ]
    exact congrArg₂ (· + ·) (pull_fsO1_ptMap Z σ Y.ι rfl ga ha₂ ha₁ _ y)
      (pull_fsO1_ptMap Z σ fb hfb gb hb₂ hb₁' _ y)
  have mem (i : (L.B.pull Z.j).ι) (y : Pts Y σ) (hy : y ∈ ptsIn Y.str σ ((L.B.pull Z.j).U i)) :
      y ∈ ptsIn Y.str σ (((O1 F Y.N).pull Y.ι).U (i PUnit.unit).1) ∧
        y ∈ ptsIn Y.str σ (((O1 F b).pull fb).U (i PUnit.unit).2) := by
    have h1 := mem_ptsIn_inf.1 (mem_of_mem_linComb (m := fun _ => OfModel.ptMap Z σ y) (fun _ => rfl) hy PUnit.unit)
    have ha := mem_ptsIn.1 (mem_of_mem_linComb (m := fun _ => PtsOver.map ga ha₂ _ (OfModel.ptMap Z σ y))
      (fun _ => rfl) h1.1 PUnit.unit)
    have hb := mem_ptsIn.1 (mem_of_mem_linComb (m := fun _ => PtsOver.map gb hb₂ _ (OfModel.ptMap Z σ y))
      (fun _ => rfl) h1.2 PUnit.unit)
    refine ⟨mem_ptsIn.2 (Set.mem_iInter.2 fun _ => ?_), mem_ptsIn.2 (Set.mem_iInter.2 fun _ => ?_)⟩
    · have e : ((y : Sp ℂ ⟶ Y.X) ≫ Z.j) ≫ ga = ((y : Sp ℂ ⟶ Y.X) ≫ Y.ι) ≫ baseChange Y.N α := by
        rw [Category.assoc, Category.assoc]
        exact congrArg _ ha₁
      have ha' := ha
      change (((y : Sp ℂ ⟶ Y.X) ≫ Z.j) ≫ ga).base (IsLocalRing.closedPoint ℂ) ∈
        chart (𝓞 F) Y.N ((i PUnit.unit).1 PUnit.unit) at ha'
      rw [e] at ha'
      have hm : ((y : Sp ℂ ⟶ Y.X) ≫ Y.ι).base (IsLocalRing.closedPoint ℂ) ∈
          chart F Y.N ((i PUnit.unit).1 PUnit.unit) := by
        exact (SetLike.ext_iff.1 (baseChange_preimage_chart Y.N α ((i PUnit.unit).1 PUnit.unit)) _).1 ha'
      exact hm
    · have e : ((y : Sp ℂ ⟶ Y.X) ≫ Z.j) ≫ gb = ((y : Sp ℂ ⟶ Y.X) ≫ fb) ≫ baseChange b α := by
        rw [Category.assoc, Category.assoc]
        exact congrArg _ hb₁'
      have hb' := hb
      change (((y : Sp ℂ ⟶ Y.X) ≫ Z.j) ≫ gb).base (IsLocalRing.closedPoint ℂ) ∈
        chart (𝓞 F) b ((i PUnit.unit).2 PUnit.unit) at hb'
      rw [e] at hb'
      have hm : ((y : Sp ℂ ⟶ Y.X) ≫ fb).base (IsLocalRing.closedPoint ℂ) ∈
          chart F b ((i PUnit.unit).2 PUnit.unit) := by
        exact (SetLike.ext_iff.1 (baseChange_preimage_chart b α ((i PUnit.unit).2 PUnit.unit)) _).1 hb'
      exact hm
  have hs : (pullW Z L σ).IsSmooth (Y.an σ) := by
    refine (Weight.isCInf_iff_isSmooth (Y.an σ)).1 fun i y hy => ?_
    obtain ⟨m1, m2⟩ := mem i y hy
    exact (((Weight.isCInf_iff_isSmooth (Y.an σ)).2 sa _ y m1).add
      ((Weight.isCInf_iff_isSmooth (Y.an σ)).2 sb' _ y m2)).congr (.of_forall fun z => eq i z)
  refine ⟨hs, fun i c y hy ξ hξ => ?_⟩
  obtain ⟨m1, m2⟩ := mem i y hy.2
  have e' : (pullW Z L σ).φ i = fun z => ψa.φ (i PUnit.unit).1 z + ψb.φ (i PUnit.unit).2 z := funext (eq i)
  show 0 < ((Y.an σ).chart c).levi ((pullW Z L σ).φ i) y ξ
  rw [e']
  refine lt_of_lt_of_eq ?_ (AlgChart.levi_add (sa.contDiffAt_two hy.1 m1) (sb'.contDiffAt_two hy.1 m2) ξ).symm
  exact add_pos_of_pos_of_nonneg (pa _ c y ⟨hy.1, m1⟩ ξ hξ) (pb _ c y ⟨hy.1, m2⟩ ξ)
end GlobalTheory.AmpleModelPos
