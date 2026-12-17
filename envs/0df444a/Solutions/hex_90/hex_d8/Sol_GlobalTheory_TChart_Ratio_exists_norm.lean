-- Prove2me | solution 1 for GlobalTheory.TChart.Ratio.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:24:05.47914+00:00
-- url     : https://prove2.me/submissions/b13d72b7-7b46-4e01-81af-0d7311035582

import Mathlib
import Definitions.hex_69.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRel
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisedIsoPulledBackPeriodRelation
import Theorems.hex_0c.hex_8a.Thm_GlobalTheory_TChart_Ratio_isoVal_trans
import Theorems.hex_82.hex_8b.Thm_GlobalTheory_TChart_Ratio_origin_pts
import Theorems.hex_d8.hex_cc.Thm_GlobalTheory_TChart_Ratio_tr_origin
import Theorems.hex_4d.hex_75.Thm_GlobalTheory_TChart_Ratio_scale_isGen
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_f6.hex_8c.Thm_GlobalTheory_CubeLift_Reduces_scale
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_3d.hex_a0.Thm_GlobalTheory_FieldBaseChange_isoVal_trans
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_66.hex_ae.Thm_GlobalTheory_LabelsAgree_exists_good
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_a1.hex_d4.Thm_GlobalTheory_RigidGeneric_Pulls_scale
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_3f.hex_d5.Thm_GlobalTheory_SS_StalkDer_gm_res
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_a5.hex_e7.Thm_GlobalTheory_TorsFrameInt_scale_isGen
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_86.hex_18.Thm_GlobalTheory_TorusConst_exists_good
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_ZM_SegreCoord_scale
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TChart GlobalTheory.TChart.Ratio
namespace GlobalTheory.TChart.Ratio
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {S S₁ : Scheme.{0}} {B : Over S} {B₁ : Over S₁}
    {B' : Over (Sp R)} [GrpObj B] [IsCommMonObj B] [GrpObj B₁] [IsCommMonObj B₁] [GrpObj B'] {M : LB B.left}
    {M₁ : LB B₁.left} (hM : M.IsLB) (hM₁ : M₁.IsLB) {f : Sp R ⟶ S} {f₁ : Sp R ⟶ S₁} {β : B'.left ⟶ B.left}
    {β₁ : B'.left ⟶ B₁.left} (h : IsGrpPullback B' B f β) (h₁ : IsGrpPullback B' B₁ f₁ β₁)
    {β₂ : (G2 B').left ⟶ (G2 B).left} {β₂' : (G2 B').left ⟶ (G2 B₁).left} (hs : IsSquare β β₂) (hs₁ : IsSquare β₁ β₂')
    (H : LBIso ((abelian₂ B M).pull β₂) ((abelian₂ B₁ M₁).pull β₂')) :
    ∃ w : LB.Iso ((abelian₂ B M).pull β₂) ((abelian₂ B₁ M₁).pull β₂'), w.IsGen ∧ IsNormIso w := by
  obtain ⟨w, hw⟩ := H
  let T : Over (Sp R) := Over.mk (𝟙 (Sp R))
  let ρ : TK R ⟶ T := Over.homMk (jK R) (Category.comp_id _)
  let e : Sp R ⟶ (G2 B').left := (lift (1 : T ⟶ B') (1 : T ⟶ B')).left
  have he : jK R ≫ e = (lift (1 : TK R ⟶ B') (1 : TK R ⟶ B')).left := by
    have : ρ ≫ lift (1 : T ⟶ B') (1 : T ⟶ B') = lift (1 : TK R ⟶ B') (1 : TK R ⟶ B') := by
      rw [comp_lift, MonObj.comp_one]
    exact congrArg (·.left) this
  let m : Sp R := closedPoint R
  obtain ⟨i, hi⟩ := exists_chart hM (((1 : T ⟶ B').left ≫ β) m)
  obtain ⟨i₁, hi₁⟩ := exists_chart hM₁ (((1 : T ⟶ B').left ≫ β₁) m)
  let P : (LB.div ((abelian₂ B₁ M₁).pull β₂') ((abelian₂ B M).pull β₂)).ι := (fun _ _ => i₁, fun _ _ => i)
  have hm : e m ∈ (LB.div ((abelian₂ B₁ M₁).pull β₂') ((abelian₂ B M).pull β₂)).U P :=
    ⟨mem_pull.2 (Set.mem_iInter.2 fun I => by
        have := congrArg (fun q => q m) (origin_pts h₁ hs₁ T I.down)
        exact (congrArg (· ∈ M₁.U i₁) this).mpr hi₁),
      mem_pull.2 (Set.mem_iInter.2 fun I => by
        have := congrArg (fun q => q m) (origin_pts h hs T I.down)
        exact (congrArg (· ∈ M.U i) this).mpr hi)⟩
  have htop : (⊤ : (Sp R).Opens) ≤ e ⁻¹ᵁ (LB.div ((abelian₂ B₁ M₁).pull β₂') ((abelian₂ B M).pull β₂)).U P :=
    ((IsLocalRing.closedPoint_mem_iff _).1 hm).ge
  let u : Γ(Sp R, ⊤)ˣ := res htop (pullU e _ (w.s P))
  refine ⟨scale w (pullU (G2 B').hom ⊤ u)⁻¹, scale_isGen hw _, fun z J J' hJ hJ' => ?_⟩
  have hz : (lift (1 : TK R ⟶ B') (1 : TK R ⟶ B')).left z ∈
      (LB.div ((abelian₂ B₁ M₁).pull β₂') ((abelian₂ B M).pull β₂)).U P := by
    rw [← he]; exact htop (Set.mem_univ (jK R z))
  obtain ⟨J₀, hJ₀, e₀⟩ := exists_good M₁ hM₁ z (K := PUnit) (fun _ => (1 : TK R ⟶ B').left ≫ β₁) (fun _ => i₁)
    (fun _ _ _ => rfl) (fun _ => by
      have := congrArg (fun q => q z) (origin_pts h₁ hs₁ (TK R) ∅)
      exact (congrArg (· ∈ M₁.U i₁) this).mp (Set.mem_iInter.1 (mem_pull.1 hz.1) ⟨∅⟩))
  obtain ⟨J₀', hJ₀', e₀'⟩ := exists_good M hM z (K := PUnit) (fun _ => (1 : TK R ⟶ B').left ≫ β) (fun _ => i)
    (fun _ _ _ => rfl) (fun _ => by
      have := congrArg (fun q => q z) (origin_pts h hs (TK R) ∅)
      exact (congrArg (· ∈ M.U i) this).mp (Set.mem_iInter.1 (mem_pull.1 hz.2) ⟨∅⟩))
  rw [isoVal_trans (scale_isGen hw _) _ hJ hJ₀ hJ' hJ₀', tr_origin h hs, tr_origin h₁ hs₁, inv_one, _root_.mul_one,
    _root_.one_mul]
  have hP : ((fun _ I => J₀ ((lift (1 : TK R ⟶ B') (1 : TK R ⟶ B')).left ≫ β₂' ≫ (psum B₁ (x2 B₁) I.down).left),
      fun _ I => J₀' ((lift (1 : TK R ⟶ B') (1 : TK R ⟶ B')).left ≫ β₂ ≫ (psum B (x2 B) I.down).left)) :
        (LB.div ((abelian₂ B₁ M₁).pull β₂') ((abelian₂ B M).pull β₂)).ι) = P :=
    Prod.ext (funext fun _ => funext fun I => (congrArg J₀ (origin_pts h₁ hs₁ (TK R) I.down)).trans (e₀ PUnit.unit))
      (funext fun _ => funext fun I => (congrArg J₀' (origin_pts h hs (TK R) I.down)).trans (e₀' PUnit.unit))
  refine (congrArg (fun Q => gm (lift (1 : TK R ⟶ B') (1 : TK R ⟶ B')).left z _
    ((scale w (pullU (G2 B').hom ⊤ u)⁻¹).s Q)) hP).trans ?_
  refine (map_mul _ _ _).trans (mul_eq_one_iff_eq_inv.2 ?_)
  refine Eq.symm ((congrArg (·⁻¹) ((gm_res _ z _ hz _).trans (map_inv _ _))).trans ((inv_inv _).trans ?_))
  refine (gm_pull _ (G2 B').hom z ⊤ trivial u).trans ?_
  refine (congrArg (fun q => gm q z ⊤ u) (Over.w (lift (1 : TK R ⟶ B') (1 : TK R ⟶ B')))).trans ?_
  refine (gm_res (jK R) z htop trivial _).trans ((gm_pull (jK R) e z _ (htop (Set.mem_univ _)) _).trans ?_)
  exact congrArg (fun q => gm q z _ (w.s P)) he
end GlobalTheory.TChart.Ratio
