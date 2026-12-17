-- Prove2me | solution 1 for GlobalTheory.TInj.exists_tautPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:25:18.605068+00:00
-- url     : https://prove2.me/submissions/6c8d703f-f4fd-40b5-ae8a-f0de5cccef88

import Mathlib
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_45.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGensOfDataFrom
import Definitions.hex_f3.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ScaleGenIsGen
import Definitions.hex_fe.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoAdditiveCubicalStructureStatement
import Definitions.hex_9d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoEqOneAlongAxesStatement
import Definitions.hex_f6.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
import Definitions.hex_0d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTautologicalPointTorusExtension
import Theorems.hex_7c.hex_74.Thm_GlobalTheory_TautGt_exists_gen_at
import Theorems.hex_32.hex_21.Thm_GlobalTheory_TautGt_val_scaleGen
import Theorems.hex_b0.hex_fe.Thm_GlobalTheory_TautGt_mult_alg
import Theorems.hex_a1.hex_0e.Thm_GlobalTheory_TautGt_kU_add
import Theorems.hex_06.hex_22.Thm_GlobalTheory_TautGt_kU_zero
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_3f.hex_86.Thm_GlobalTheory_CoordToExt_c_add
import Theorems.hex_be.hex_24.Thm_GlobalTheory_CubeFace_face
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_39.hex_e4.Thm_GlobalTheory_GtDescent_scaleGen_isGen
import Theorems.hex_e4.hex_9f.Thm_GlobalTheory_HolGen_val_pull
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_d5.hex_d5.Thm_GlobalTheory_PreUnifLocal_IsQuotIso_isGen
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_3d.hex_5d.Thm_GlobalTheory_T_mumfordBundleIso_additive_cubicalStructure
import Theorems.hex_89.hex_1e.Thm_GlobalTheory_T_mumford_bundle_iso_eq_one_along_axes
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_5f.hex_b5.Thm_GlobalTheory_WeilExp_val_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
import Theorems.hex_e8.hex_7d.Thm_P2M_GlobalTheory_PolDeg_TautBaseModel_c__zero_fa9c820519de
import Theorems.hex_2b.hex_a4.Thm_P2M_GlobalTheory_PolDeg_TautBase_c__zero_c30f2ad1fa8e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_7f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_scaleGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_fc.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_scaleGen_isGen
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.UT GlobalTheory.Mum.Two
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TInj
noncomputable section
noncomputable section
open GlobalTheory.TautGt
namespace GlobalTheory.TInj
theorem _root_.solution : ∀ {o W : Type} [CommRing o] [CommRing W] [IsLocalRing W] (T : TautBase o W) {I : Type} [Fintype I] (ε : I → LinearMap.BilinForm ℤ (Fin T.r → ℤ)) (n : ℕ) (V : Type) [CommRing V] [IsDomain V] (D : DegPre V) (ω : W →+* V) (s : I → V) (e : D.X ≃+ (Fin T.r → ℤ)) (β : D.P.A.left ⟶ T.B.left) (ββ : (G2 D.P.A).left ⟶ (G2 T.B).left) (w : LB.Iso (abelian₂ D.P.A D.P.L) ((abelian₂ T.B T.M.L).pull ββ)), D.TauBimult → From T ω s ε n D e β ββ w → (∀ i, s i ≠ 0) → ∀ (F : Type) [Field F] [Algebra (FractionRing V) F] (a : Fin T.r → ℤ), ∃ g : GtPtF D F, TautPt T ω s ε n D e β ββ w F a g := by
  intro o W _ _ _ T I _ ε n V _ _ D ω s e β ββ w hB hF hs F _ _ a
  have hF' := hF
  obtain ⟨hpb, hsq, hw, hc, -⟩ := hF
  have hι : (toUnit (TF (R := V) F)).left = (TF (R := V) F).hom := rfl
  let bL : (TF (R := V) F).left ⟶ D.P.A.left :=
    hpb.1.lift ((TF (R := V) F).hom ≫ spMap ω ≫ (T.c₀ a).left) (TF (R := V) F).hom (by
      rw [Category.assoc, Category.assoc, Over.w (T.c₀ a)]; rfl)
  let b : TF (R := V) F ⟶ D.P.A := Over.homMk bL (hpb.1.lift_snd _ _ _)
  have hb : b.left ≫ β = (TF (R := V) F).hom ≫ spMap ω ≫ (T.c₀ a).left := hpb.1.lift_fst _ _ _
  have hx : ∀ χ : D.X, (DegPre.cF D F χ).left ≫ β = (TF (R := V) F).hom ≫ spMap ω ≫ (T.c₀ ((n : ℤ) • e χ)).left :=
    fun χ => by
      show ((toUnit (TF (R := V) F)).left ≫ (D.c χ).left) ≫ β = _
      rw [Category.assoc, hc χ, hι]
  have key := fun χ : D.X => exists_gen_at T.M.isLB D.P.isLB ω hsq w hw (DegPre.cF D F χ) b
    (T.c₀ ((n : ℤ) • e χ)) (T.c₀ a) (hx χ) hb (T.τ₀ _ _) (T.τ₀_gen _ _)
  choose τ hτg hτv using key
  have hval : ∀ χ z J J', Good T.M.L z J → Good D.P.L z J' →
      val (scaleGen (τ χ) (unitOn (kU s hs ε F (e χ) a))) (𝟙 _) z J' =
        gm (𝟙 (TF (R := V) F).left) z ⊤ (unitOn (kU s hs ε F (e χ) a)) *
          (lamVal w (lift (DegPre.cF D F χ) b).left z J J' *
            val (T.τ₀ ((n : ℤ) • e χ) a) ((TF (R := V) F).hom ≫ spMap ω) z J) := fun χ z J J' hJ hJ' => by
    rw [val_scaleGen _ _ _ _ hJ', hτv χ z J J' hJ hJ']
  have hτ0 : ∀ y J, Good T.M.L y J → val (T.τ₀ 0 a) ((TF (R := V) F).hom ≫ spMap ω) y J = 1 := fun y J hJ => by
    have C : LB.Gen.Corr T.M.L _ _ _ _ (T.τ₀ 0 a) (LB.oneGen T.M.L) := corr_of_val T.M.isLB fun y J hJ =>
      (show val (T.τ₀ 0 a) (𝟙 _) y J = 1 by
        have h := T.τ₀_add 0 0 a y J hJ
        have f : cubV T.cub y J (T.c₀ 0) (T.c₀ 0) (T.c₀ a) = 1 := by
          rw [TautBase.c₀_zero]; exact (isCub_cubV T.cub hJ).face _ _
        rw [f, _root_.mul_one, add_zero] at h
        exact mul_eq_left.1 h.symm).trans (val_one _).symm
    exact (val_corr hJ C _).trans (val_one _)
  have hc0 : D.c 0 = 1 := mul_eq_left.1 ((D.c_add 0 0).symm.trans (by rw [add_zero]))
  have hcF0 : DegPre.cF D F 0 = 1 := by
    show toUnit _ ≫ D.c 0 = 1
    rw [hc0, MonObj.comp_one]
  have hcF : ∀ χ χ', DegPre.cF D F (χ + χ') = DegPre.cF D F χ * DegPre.cF D F χ' := fun χ χ' => by
    show toUnit _ ≫ D.c (χ + χ') = _
    rw [D.c_add]
    exact MonObj.comp_mul _ _ _
  have unitOn_mul : ∀ k k' : Fˣ, unitOn (k * k') = unitOn k * unitOn k' := fun k k' => map_mul _ _ _
  refine ⟨{ b := b
            s := fun χ => scaleGen (τ χ) (unitOn (kU s hs ε F (e χ) a))
            isGen := fun χ => scaleGen_isGen D.P.isLB _ (hτg χ) _
            s_zero := ?_
            mult := ?_ }, hb, fun χ => ⟨kU s hs ε F (e χ) a, rfl, fun z J J' hJ hJ' => hval χ z J J' hJ hJ'⟩⟩
  · refine corr_of_val D.P.isLB fun y J' hJ' => ?_
    choose J hJ using fun ψ : (TF (R := V) F).left ⟶ T.B.left => exists_chart T.M.isLB (ψ y)
    refine (hval 0 y J J' hJ hJ').trans (Eq.trans ?_ (val_one _).symm)
    rw [map_zero e, kU_zero, smul_zero, hτ0 y J hJ, hcF0,
      (GlobalTheory.T.mumford_bundle_iso_eq_one_along_axes T ε n V D ω s e β ββ w hB hF' (TF (R := V) F) b y J J' hJ hJ').1,
      show unitOn (1 : Fˣ) = 1 from map_one _, map_one, _root_.mul_one, _root_.mul_one]
  · intro χ χ'
    refine corr_of_val D.P.isLB fun y J' hJ' => ?_
    choose J hJ using fun ψ : (TF (R := V) F).left ⟶ T.B.left => exists_chart T.M.isLB (ψ y)
    have hcub : val (DegPre.cubAt D F (DegPre.cF D F χ) (DegPre.cF D F χ') b) (𝟙 _) y J' =
        cubV D.cub y J' (DegPre.cF D F χ) (DegPre.cF D F χ') b := by
      unfold DegPre.cubAt
      refine (val_pull hJ' _ _ _).trans ?_
      rw [Category.id_comp]
      rfl
    let r := (TF (R := V) F).hom ≫ spMap ω
    let ρ := toUnit (Over.mk r)
    have W1 := (GlobalTheory.T.mumfordBundleIso_additive_cubicalStructure T ε n V D ω s e β ββ w hB hF' (TF (R := V) F) (DegPre.cF D F χ) (DegPre.cF D F χ') b
      (ρ ≫ T.c₀ ((n : ℤ) • e χ)) (ρ ≫ T.c₀ ((n : ℤ) • e χ')) (ρ ≫ T.c₀ a) ((hx χ).trans (Category.assoc _ _ _).symm)
      ((hx χ').trans (Category.assoc _ _ _).symm) (hb.trans (Category.assoc _ _ _).symm) y J J' hJ hJ').1
    have T1 : val (T.τ₀ ((n : ℤ) • e χ + (n : ℤ) • e χ') a) r y J *
        @id ((TF (R := V) F).left.presheaf.stalk y)ˣ
          (cubV T.cub y J (ρ ≫ T.c₀ ((n : ℤ) • e χ)) (ρ ≫ T.c₀ ((n : ℤ) • e χ')) (ρ ≫ T.c₀ a)) =
        val (T.τ₀ ((n : ℤ) • e χ) a) r y J * val (T.τ₀ ((n : ℤ) • e χ') a) r y J := by
      have C : LB.Gen.Corr T.M.L _ _ _ _
          (LB.mulGen T.M.L _ _ _ _ (T.τ₀ ((n : ℤ) • e χ + (n : ℤ) • e χ') a)
            (LB.pullGen T.M.L (thφ T.B (x3 T.B)) thε T.cub.t
              (lift (T.c₀ ((n : ℤ) • e χ)) (lift (T.c₀ ((n : ℤ) • e χ')) (T.c₀ a))).left))
          (LB.mulGen T.M.L _ _ _ _ (T.τ₀ ((n : ℤ) • e χ) a) (T.τ₀ ((n : ℤ) • e χ') a)) :=
        corr_of_val T.M.isLB fun y J hJ => by
          refine (val_mul hJ _ _ _).trans (Eq.trans ?_ (val_mul hJ _ _ _).symm)
          refine (congrArg (_ * ·) ((val_pull hJ _ _ _).trans ?_)).trans (T.τ₀_add _ _ a y J hJ)
          rw [Category.id_comp]
          rfl
      have h1 := (val_mul hJ _ _ _).symm.trans ((val_corr hJ C r).trans (val_mul hJ _ _ _))
      refine Eq.trans ?_ h1
      exact congrArg (_ * ·) (val_cub T.cub ρ hJ _ _ _).symm
    refine (val_mul hJ' _ _ _).trans (Eq.trans ?_ (val_mul hJ' _ _ _).symm)
    refine (congrArg₂ (· * ·) (hval (χ + χ') y J J' hJ hJ') hcub).trans
      (Eq.trans ?_ (congrArg₂ (· * ·) (hval χ y J J' hJ hJ') (hval χ' y J J' hJ hJ')).symm)
    rw [hcF, map_add e, kU_add, smul_add, unitOn_mul, map_mul]
    exact mult_alg _ _ _ _ _ _ _ _ _ _ W1 T1
end GlobalTheory.TInj
