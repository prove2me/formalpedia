-- Prove2me | solution 1 for GlobalTheory.LocM.Cht.FamPf.fam_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:30:22.68306+00:00
-- url     : https://prove2.me/submissions/a9c4a867-71d2-4ad4-8b43-7f9630393d23

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartExtensionHolds
import Definitions.hex_3b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFlagBaseHolds
import Definitions.hex_fa.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameMoveHolds
import Definitions.hex_5a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartCocycleHolds
import Definitions.hex_68.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTowerHolds
import Definitions.hex_67.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameOfFlagAt
import Theorems.hex_83.hex_97.Thm_GlobalTheory_LocM_Cht_FamPf_vec_eq_of_cart
import Theorems.hex_b2.hex_d3.Thm_GlobalTheory_LocM_Cht_FamPf_x0_trans
import Theorems.hex_e1.hex_5b.Thm_GlobalTheory_LocM_Cht_FamPf_x0_s
import Theorems.hex_45.hex_d6.Thm_GlobalTheory_LocM_Cht_FamPf_fK_agree
import Theorems.hex_81.hex_f2.Thm_GlobalTheory_LocM_Cht_FamPf_frame_of_flagAt
import Theorems.hex_67.hex_58.Thm_GlobalTheory_LocM_Cht_FamPf_vec_cocycle
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_ac.hex_70.Thm_GlobalTheory_HeckeTate_IsUnimod_bij
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_2e.hex_e5.Thm_GlobalTheory_LocM_Cht_exists_isTrans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_9a.hex_82.Thm_GlobalTheory_PreUnif_IsPullMap_compat
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.FamPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
open Classical
namespace GlobalTheory.LocM.Cht.FamPf
theorem _root_.solution (hE : ExtendSt) (hM : FrameMoveSt) (hC : CocycleSt) (hN : N2 Y) {C : SCF p}
    (P : ∀ i : Idx H p, PointsOfFlagModel.PtC (Y i) C)
    (hP : ∀ (i i' : Idx H p) (τ : (Y i').X ⟶ (Y i).X) (mu : SABMap (Y i').t (Y i).t τ), i.l.Dvd i'.l → IsTrans i i' τ mu →
      (P i').yt ≫ τ = (P i).yt)
    (Z : Mdl Y i₀) (y : PtAt Z C) (hy : y.P = P Z.i) (u : Vecs Dw (Y Z.i).t ↥C.S) (hu : Z.FlagAt y.gen u) :
    ∃ fam : Fam Y i₀ C, fam.pt Z = y ∧ ∀ (Z' : Mdl Y i₀) (τ : (Y Z.i).X ⟶ (Y Z'.i).X) (mu : SABMap (Y Z.i).t (Y Z'.i).t τ),
      Z'.i.l.Dvd Z.i.l → IsTrans Z'.i Z.i τ mu →
      (fam.pt Z').gen ≫ Z'.π = (P Z'.i).x0 ∧ Z'.FlagAt (fam.pt Z').gen (fun σ i => u σ i ≫ mu.φ) := by
  have tr : ∀ Z' : Mdl Y i₀, ∃ (τ : (Y Z'.i).X ⟶ (Y i₀).X) (mu : SABMap (Y Z'.i).t (Y i₀).t τ), IsTrans i₀ Z'.i τ mu :=
    fun Z' => ⟨_, exists_isTrans hN i₀ Z'.i Z'.dvd Z'.le⟩
  choose τ₀ mu₀ h₀ using tr
  have hyg : y.gen ≫ Z.π = (P Z.i).x0 := by
    have e : (P Z.i).x0 = spMap (intO ↥C.S).subtype ≫ (P Z.i).yt := (P Z.i).ext.symm
    rw [e, ← hy, ← y.z_π, PtAt.gen, Category.assoc]
  let u₀ : Vecs Dw (Y i₀).t ↥C.S := fun σ i => u σ i ≫ (mu₀ Z).φ
  have hu₀ : IsFrame (Y i₀).t (P i₀).fK (P i₀).x0 u₀ := by
    have h1 := (hM E H Dw i₀.l Z.i.l i₀.c Z.i.c _ _ (Y i₀).t (Y Z.i).t (τ₀ Z) (mu₀ Z) ↥C.S (P i₀).fK (P Z.i).fK (P Z.i).x0
      (fK_agree Z.le (h₀ Z) _ _ (hP _ _ _ _ Z.dvd (h₀ Z)))).1 u (frame_of_flagAt Z (P Z.i) y.gen hyg u hu)
    rw [x0_trans _ _ (hP _ _ _ _ Z.dvd (h₀ Z))] at h1
    exact h1

  let Good : ∀ Z' : Mdl Y i₀, (Sp ↥C.S ⟶ Z'.X) → Vecs Dw (Y Z'.i).t ↥C.S → Prop := fun Z' g u' =>
    g ≫ Z'.π = (P Z'.i).x0 ∧ Z'.FlagAt g u' ∧ ∀ σ i, u' σ i ≫ (mu₀ Z').φ = u₀ σ i
  have good_y : Good Z y.gen u := ⟨hyg, hu, fun _ _ => rfl⟩
  have ex : ∀ Z' : Mdl Y i₀, ∃ (q : PtAt Z' C) (u' : Vecs Dw (Y Z'.i).t ↥C.S), Good Z' q.gen u' := by
    intro Z'
    have hx := hP _ _ _ _ Z'.dvd (h₀ Z')
    obtain ⟨u', hu', e⟩ := (hM E H Dw i₀.l Z'.i.l i₀.c Z'.i.c _ _ (Y i₀).t (Y Z'.i).t (τ₀ Z') (mu₀ Z') ↥C.S (P i₀).fK
      (P Z'.i).fK (P Z'.i).x0 (fK_agree Z'.le (h₀ Z') _ _ hx)).2 u₀ (by rw [x0_trans _ _ hx]; exact hu₀)
    obtain ⟨w', ⟨hw1, hw2⟩, -⟩ := Z'.bij ↥C.S (P Z'.i).fK (P Z'.i).y (P Z'.i).y_over u' hu'
    have hr : Set.range w' ⊆ Z'.opn := by
      rintro _ ⟨s, rfl⟩
      refine ⟨(P Z'.i).y s, ?_⟩
      exact (congrArg (fun f => f s) hw1).symm
    have hs : w' ≫ Z'.s = spMap ((intO ↥C.S).subtype.comp (P Z'.i).alg) := by
      rw [← Z'.π_s, ← Category.assoc, hw1, (P Z'.i).compat]
      exact x0_s (P Z'.i)
    obtain ⟨q, hq⟩ := (hE E H Dw Xo p W Y i₀).2.2 Z' C w' (P Z'.i).alg hr hs
    exact ⟨q, u', by rw [hq]; exact ⟨hw1, hw2, e⟩⟩
  choose q uq hq using ex

  have key : ∀ (Z₁ Z₂ : Mdl Y i₀) (g₁ : Sp ↥C.S ⟶ Z₁.X) (g₂ : Sp ↥C.S ⟶ Z₂.X) (u₁ : Vecs Dw (Y Z₁.i).t ↥C.S)
      (u₂ : Vecs Dw (Y Z₂.i).t ↥C.S), Good Z₁ g₁ u₁ → Good Z₂ g₂ u₂ → ∀ (τ : (Y Z₁.i).X ⟶ (Y Z₂.i).X)
      (mu : SABMap (Y Z₁.i).t (Y Z₂.i).t τ), Z₂.i.l.Dvd Z₁.i.l → IsTrans Z₂.i Z₁.i τ mu →
      (fun σ i => u₁ σ i ≫ mu.φ) = u₂ := by
    intro Z₁ Z₂ g₁ g₂ u₁ u₂ G₁ G₂ τ mu hd ht
    funext σ i
    have f₁ := (frame_of_flagAt Z₁ (P Z₁.i) g₁ G₁.1 u₁ G₁.2.1).1 σ i
    have f₂ := (frame_of_flagAt Z₂ (P Z₂.i) g₂ G₂.1 u₂ G₂.2.1).1 σ i
    have hx := hP _ _ _ _ hd ht
    refine vec_eq_of_cart (mu₀ Z₂) ?_ ?_
    · rw [f₂.1.1, Category.assoc, mu.cart.1.w, ← Category.assoc, f₁.1.1, Category.assoc, x0_trans _ _ hx]
    · rw [Category.assoc, G₂.2.2 σ i, ← G₁.2.2 σ i]
      exact vec_cocycle hC Z₂.dvd hd (h₀ Z₂) ht (h₀ Z₁) (u₁ σ i)
        (spMap (algebraMap ↥C.S (DualNumber ↥C.S)) ≫ (P Z₁.i).y) (by rw [f₁.1.1, Category.assoc]; rfl)
  let pt : ∀ Z' : Mdl Y i₀, PtAt Z' C := Function.update q Z y
  have hpt : pt Z = y := Function.update_self _ _ _
  have good : ∀ Z' : Mdl Y i₀, ∃ u' : Vecs Dw (Y Z'.i).t ↥C.S, Good Z' (pt Z').gen u' := by
    intro Z'
    by_cases h : Z' = Z
    · subst h
      exact ⟨u, by rw [hpt]; exact good_y⟩
    · refine ⟨uq Z', ?_⟩
      have : pt Z' = q Z' := Function.update_of_ne h _ _
      rw [this]
      exact hq Z'
  refine ⟨⟨pt, fun Z₁ Z₂ hc => ?_⟩, hpt, fun Z' τ mu hd ht => ?_⟩
  · obtain ⟨u₁, G₁⟩ := good Z₁
    obtain ⟨u₂, G₂⟩ := good Z₂
    obtain ⟨mu, ht⟩ := exists_isTrans hN Z₂.i Z₁.i hc.1 hc.2.1
    have hx := hP _ _ _ _ hc.1 ht
    refine ⟨_, mu, u₁, ht, ?_, G₁.2.1, ?_⟩
    · rw [G₂.1, ← Category.assoc, G₁.1]
      exact (x0_trans _ _ hx).symm
    · rw [key Z₁ Z₂ _ _ u₁ u₂ G₁ G₂ _ mu hc.1 ht]
      exact G₂.2.1
  · obtain ⟨u₂, G₂⟩ := good Z'
    refine ⟨G₂.1, ?_⟩
    rw [key Z Z' _ _ u u₂ good_y G₂ τ mu hd ht]
    exact G₂.2.1
end GlobalTheory.LocM.Cht.FamPf
