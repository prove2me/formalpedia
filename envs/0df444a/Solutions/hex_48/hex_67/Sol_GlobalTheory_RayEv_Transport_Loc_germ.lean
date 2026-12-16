-- Prove2me | solution 1 for GlobalTheory.RayEv.Transport.Loc.germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:57:28.70302+00:00
-- url     : https://prove2.me/submissions/52892ee6-328f-432c-a039-7a7893544c5c

import Mathlib
import Definitions.hex_25.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RosLevel
import Definitions.hex_c3.hex_d1.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_PreUniformization
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratingFramesComplete
import Definitions.hex_12.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesGeneratingAtPointStatement
import Definitions.hex_d9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetEvaluationPowerSeriesStatement
import Definitions.hex_40.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_JetSubstPSEqJetMap
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValidGaugeImpliesValid
import Theorems.hex_92.hex_67.Thm_P2M_GlobalTheory_RayEv_Transport_gs_to__59b77e0b42c1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_c7.hex_b3.Thm_GlobalTheory_ArcPts_IsFactor_sum
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_2d.hex_04.Thm_GlobalTheory_AugCot_map_surjective
import Theorems.hex_29.hex_f5.Thm_GlobalTheory_CartierDual_map_injective
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_e6.hex_47.Thm_GlobalTheory_HTLat_Tate_map_injective
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6b.hex_d0.Thm_GlobalTheory_MatchCoord_MeetsOpens_fn_ext
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_84.hex_51.Thm_GlobalTheory_T_frames_generating_at_point
import Theorems.hex_9b.hex_76.Thm_GlobalTheory_T_jet_evaluation_power_series
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_2f.hex_e6.Thm_GlobalTheory_TorusModel_isPull_iff
import Theorems.hex_84.hex_8c.Thm_GlobalTheory_TranslMove_exists_good_pt
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_a1.hex_4e.Thm_P2M_GlobalTheory_RayEv_Ray___b_1d691a980158
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b9.hex_fe.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_ext
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR (pGl fGl)
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.FormalPoint GlobalTheory.AdicColimit
open GlobalTheory.TorusInvariance (wVal)
open GlobalTheory.EndRosati (push)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RayEv GlobalTheory.RayEv.Transport
open GlobalTheory.TorusModel
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegData R (maximalIdeal R)}
  {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] (U : UnifPre (maximalIdeal R) D A G)
  {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X] {oa : D.toPre.OAct O} (Y : Ray oa)
variable {U Y}
variable [IsNoetherianRing R] [hc : IsAdicComplete (maximalIdeal R) R]
namespace GlobalTheory.RayEv.Transport
namespace Loc
theorem _root_.solution {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] (f : R →+* C)
    (hf : ∀ r, ‖f r‖ ≤ 1) (hf' : ∀ r ∈ maximalIdeal R, ‖f r‖ < 1) {ρ : Type} [Fintype ρ] [DecidableEq ρ] {m : ℕ}
    {x : overAt (spMap f) (Jet C ρ m) ⟶ Y.H} {x' : overAt (spMap f) (Jet C ρ m) ⟶ G} {e' : Frame U.LG.L x'.left}
    {e : Frame D.toPre.P.L (x ≫ Y.q).left} (h : Loc U Y x x' e' e) {k : ℕ} {σ : H0 U.LG.L k}
    {F : ∀ α, D.toPre.SecB k α} (hF : ∀ l, U.ExpandsAt l k σ F) {g : D.toPre.X → MvPowerSeries ρ C}
    (hg : ∀ α y J, Good D.toPre.P.L y J → sval (F α) (x ≫ Y.q).left y J * (val ((Y.Φ _ x).s α) (𝟙 _) y J).val =
      gs (𝟙 _) y ⊤ (toΓ _ (psJet m (g α))) * (val e (𝟙 _) y J ^ k).val) :
    (∀ n : ρ →₀ ℕ, (n.sum fun _ k => k) ≤ m → Summable fun α => MvPowerSeries.coeff n (g α)) ∧
      ∀ g₀ : MvPowerSeries ρ C, (∀ n : ρ →₀ ℕ, HasSum (fun α => MvPowerSeries.coeff n (g α)) (MvPowerSeries.coeff n g₀)) →
        ∀ y J, Good U.LG.L y J →
          sval σ x'.left y J = gs (𝟙 _) y ⊤ (toΓ _ (psJet m g₀)) * (val e' (𝟙 _) y J ^ k).val := by
  obtain ⟨W, _, _, _, _, l, w, w', c', c, u, hw, rfl, rfl, a', a, fr, v', v⟩ := h
  obtain ⟨κ, hκ⟩ : ∃ κ : W →+* Jet C ρ m, spMap κ = l.left := by
    obtain ⟨κ, hκ⟩ := Spec.map_surjective (show Spec (.of (Jet C ρ m)) ⟶ Spec (.of W) from l.left)
    exact ⟨κ.hom, hκ⟩
  have hκ' : ∀ r, κ (algebraMap R W r) = algebraMap C (Jet C ρ m) (f r) := fun r => by
    have h₁ : spMap κ ≫ spMap (algebraMap R W) = spMap (algebraMap C (Jet C ρ m)) ≫ spMap f :=
      (congrArg (· ≫ spMap (algebraMap R W)) hκ).trans (Over.w l)
    rw [← Spec.map_comp, ← Spec.map_comp] at h₁
    exact congrArg (fun q => q.hom r) (Spec.map_injective h₁)
  obtain ⟨s, t, hs, ht, hst⟩ := GlobalTheory.T.frames_generating_at_point R _ D A G U W (algebraMap R W) _ w' hw _
    (congrArg (·.left) (Y.Φ_b w)) c' c a' a fr k σ F hF
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Jet C ρ m, toΓ _ u₀ = (u⁻¹ ^ k).val :=
    ⟨(Scheme.ΓSpecIso (.of (Jet C ρ m))).hom.hom (u⁻¹ ^ k).val, Iso.hom_inv_id_apply _ _⟩
  have key : ∀ (y : Sp (Jet C ρ m)) (a : W) (b : ((Sp (Jet C ρ m)).presheaf.stalk y)ˣ),
      gs (𝟙 _) y ⊤ (toΓ _ (u₀ * κ a)) * ((gm (𝟙 (Sp (Jet C ρ m))) y ⊤ u * b) ^ k).val =
        gs (spMap κ) y ⊤ (toΓ W a) * (b ^ k).val := fun y a b => by
    rw [gs_toΓ, map_mul, gs_mul _ y ⊤ trivial, hu₀]
    erw [gs_unit (𝟙 (Sp (Jet C ρ m))) y ⊤ trivial]
    rw [map_pow, map_inv, mul_right_comm, ← Units.val_mul, ← mul_pow, inv_mul_cancel_left, mul_comm]
  obtain ⟨h₁, h₂⟩ := GlobalTheory.T.jet_evaluation_power_series C R _ (maximalIdeal R).fg_of_isNoetherianRing f hf hf' W ρ m κ hκ' _ s t hst u₀ g
    fun α => (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (Jet C ρ m))).inv).1
      (fn_ext (V := ⊤) fun y _ => by
        obtain ⟨J, hJ⟩ := UU.exists_good_pt D.toPre.P.isLB y
        have e₁ := hg α y J hJ
        have e₂ := ht α _ l.left y J hJ
        have e₃ := ((isPull_iff _ _ _).1 (Y.rep.1 _ _ l w)).2 α y J hJ
        have e₄ := v _ (𝟙 _) y J hJ
        rw [Category.id_comp] at e₄
        refine (val e (𝟙 _) y J ^ k).mul_left_inj.1 (e₁.symm.trans ?_)
        rw [e₄]
        refine Eq.trans ?_ (key y (t α) (val c l.left y J)).symm
        rw [hκ]
        refine Eq.trans (congrArg₂ (· * ·) ?_ (congrArg Units.val e₃)) e₂
        rw [Category.assoc]
        rfl)
  refine ⟨h₁, fun g₀ hg₀ y J hJ => ?_⟩
  have e₄ := v' _ (𝟙 _) y J hJ
  rw [Category.id_comp] at e₄
  rw [h₂ g₀ fun n _ => hg₀ n, e₄]
  refine (hs _ l.left y J hJ).trans (Eq.trans ?_ (key y s _).symm)
  rw [hκ]
end Loc
end GlobalTheory.RayEv.Transport
