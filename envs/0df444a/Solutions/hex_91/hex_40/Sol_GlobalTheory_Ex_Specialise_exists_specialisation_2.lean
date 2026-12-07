-- Prove2me | solution 2 for GlobalTheory.Ex.Specialise.exists_specialisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:52:57.048032+00:00
-- url     : https://prove2.me/submissions/af3f5353-ee37-4801-95b6-551b7196410e

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_55.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarisationExtendsOverDvrGoodReductionStatement
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Definitions.hex_45.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUnitOfPowEqOne
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DeterminantConditionSpreadsOfDensePoints
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_67.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullback
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_82.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianSchemeCubicalBundleExistsAndMaps
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_01.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialisationWithThetaPoint
import Theorems.hex_4f.hex_4c.Thm_GlobalTheory_Ex_Specialise_exists_pat
import Theorems.hex_9a.hex_63.Thm_GlobalTheory_Ex_Specialise_pushHom_bijective
import Theorems.hex_43.hex_13.Thm_GlobalTheory_Ex_Specialise_preHom_bijective
import Theorems.hex_09.hex_ab.Thm_GlobalTheory_Ex_Specialise_exists_tateIso
import Theorems.hex_9d.hex_18.Thm_GlobalTheory_Ex_Specialise_isThetaPt_reduce
import Theorems.hex_7d.hex_fe.Thm_GlobalTheory_Ex_Specialise_detCond_reduce
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_34.hex_61.Thm_GlobalTheory_CM_PAT_exists_of_sabMap
import Theorems.hex_ab.hex_fc.Thm_GlobalTheory_CM_PAT_exists_pullback
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_fd.hex_df.Thm_GlobalTheory_LiePull_lieMult_pull
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_ba.hex_b6.Thm_GlobalTheory_NormRos_exists_gen_rosati
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_56.hex_4b.Thm_GlobalTheory_ThetaPtUp_isThetaPt_iff
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_97.hex_49.Thm_GlobalTheory_WeilCube_IsRatio_rosati
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Specialise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.Ex.Specialise
theorem _root_.solution : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllD fun D => ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C], (∀ n : ℕ, 0 < n → ‖(n : C)‖ = 1) → ∀ (o : Full D C) (M : Mdl o), IsProper M.t.G.hom → ∀ (S : ValuationSubring C), (∀ x, x ∈ S ↔ ‖x‖ ≤ 1) → ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (res : S →+* κ), (∀ x : S, ‖(x : C)‖ < 1 → res x = 0) → ∀ (m : ℕ) (v : D.La → S), Odd m → 3 ≤ m → o.Theta m (fun x => v x) → (∃ x, res (v x) ≠ 0) → ∃ o' : Full D κ, (∀ r : S, (r : C) = o.ρ → o'.ρ = res r) ∧ (∀ n, 0 < n → ∀ z : S, (z : C) = o.I.ζ n → (o'.I.ζ n : κ) = res z) ∧ o'.Theta m fun x => res (v x) := by
  intro hV _ _ _ _ _ _ E _ _ _ H D C _ _ _ _ _ hn o M hp S hS κ _ _ res _ m v _ hm hth hv
  letI := H.starRing
  have h₁ : Laws := hV.1.1
  have h₂ : Laws2 := hV.1.2.1
  haveI : IsDiscreteValuationRing M.W := M.cdv.1
  have hu : ∀ n : ℕ, 0 < n → IsUnit (n : S) := fun n h => by
    have h₀ : (n : C) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
    refine IsUnit.of_mul_eq_one ⟨(n : C)⁻¹, (hS _).2 (by rw [norm_inv, hn n h, inv_one])⟩ (Subtype.ext ?_)
    exact (congrArg (· * (n : C)⁻¹) (map_natCast S.subtype n)).trans (mul_inv_cancel₀ h₀)
  haveI : CharZero κ := charZero_of_inj_zero fun n h => by
    by_contra h₀
    have := (hu n (Nat.pos_of_ne_zero h₀)).map res
    rw [map_natCast] at this
    exact this.ne_zero h
  obtain ⟨T, φ, hφ, hL, ha⟩ := exists_pat h₁ h₂ o M hp
  let g : M.W →+* S := ((algebraMap (FractionRing M.W) C).comp (algebraMap M.W _)).codRestrict S
    fun w => (hS _).2 (M.ext.1 w)
  let s : Sp S ⟶ Sp M.W := spMap g
  have hs : spMap S.subtype ≫ s = jFK (R := M.W) C ≫ jK M.W := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hx : spMap S.subtype ≫ s = (baseOver (Sp C)).hom ≫ jFK (R := M.W) C ≫ jK M.W :=
    hs.trans (Category.id_comp _).symm
  have hy : spMap res ≫ s = (baseOver (Sp κ)).hom ≫ spMap res ≫ s := (Category.id_comp _).symm
  obtain ⟨T', n, -⟩ := CM.PAT.exists_pullback E H _ _ (spMap res ≫ s) T
  have hL' : LBIso T'.t.PP.L (T.t.PP.L.pull n.φ) := (CM.PAT.exists_of_sabMap E H _ _ _ T _ n).2.symm
  have b₁ := pushHom_bijective hφ (baseOver (Sp C))
  have b₂ := pushHom_bijective n.cart (baseOver (Sp κ))
  have onto : ∀ {Q Q' : Type} [Group Q] [Group Q'] {f : Q →* Q'}, Function.Bijective f → ∀ k, 0 < k → ∀ z : Q',
      z ^ k = 1 → ∃ y : Q, y ^ k = 1 ∧ f y = z := fun {Q Q'} _ _ {f} hf k _ z hz => by
    obtain ⟨y, rfl⟩ := hf.2 z
    exact ⟨y, hf.1 (by rw [map_pow, hz, map_one]), rfl⟩
  obtain ⟨I₁, e₁⟩ := TateIsoFieldExt.up D (RingHom.id C) (pushHom hφ (baseOver (Sp C)))
    (act' := fun a g => g ≫ T.t.act.act a) (e' := fun k g g' c => WeilIs T.t.G T.t.PP.L k g g' (unitOn c))
    b₁.1 (onto b₁) (fun c y => Over.OverMorphism.ext (by
      change (y.left ≫ (o.oa.act c).left) ≫ φ = (y.left ≫ φ) ≫ (T.t.act.act c).left
      rw [Category.assoc, ha, Category.assoc]))
    (fun k y y' c => (weilIs_grpPullback_of_comm _ _ _ _ _ φ _ _ T.t.PP.isLB o.P.isLB hφ hL _ k y y' _ _ _ rfl rfl).symm)
    o.I
  obtain ⟨I₂, ev, e₂, e₃, e₄⟩ := exists_tateIso h₁ T.pol (fun a => T.t.act.act a) S res hx hy I₁
  obtain ⟨I₃, e₅⟩ := TateIsoFieldExt.down D (RingHom.id κ) (pushHom n.cart (baseOver (Sp κ)))
    (act := fun a g => g ≫ T'.t.act.act a) (e := fun k g g' c => WeilIs T'.t.G T'.t.PP.L k g g' (unitOn c))
    b₂.1 (onto b₂) (fun c y => Over.OverMorphism.ext (by
      change (y.left ≫ (T'.t.act.act c).left) ≫ n.φ = (y.left ≫ n.φ) ≫ (T.t.act.act c).left
      rw [Category.assoc, n.act, Category.assoc]))
    (fun c => by haveI := T'.t.act.hom c; exact MonObj.one_comp _)
    (fun k y y' c =>
      (weilIs_grpPullback_of_comm _ _ _ _ _ n.φ _ _ T.t.PP.isLB T'.t.PP.isLB n.cart hL' _ k y y' _ _ _ rfl rfl).symm)
    I₂
  have hρ : o.ρ ∈ S := (hS _).2 (by
    have := congrArg norm o.ρ_sq
    rw [norm_pow, norm_neg, hn _ H.d_prime.pos] at this
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this).le)
  have hr : (⟨o.ρ, hρ⟩ : S) ^ 2 = -(H.d : S) := Subtype.val_injective (o.ρ_sq.trans
    ((map_neg S.subtype _).trans (congrArg Neg.neg (map_natCast S.subtype _))).symm)
  have d₁ : DetCond D T.t.act (spMap S.subtype ≫ s) o.ρ := fun τ => by
    have := o.det τ
    rw [LiePull.lieMult_pull _ _ _ _ _ _ φ T.t.act _ hφ ha, LiePull.lieMult_pull _ _ _ _ _ _ φ T.t.act _ hφ ha] at this
    rw [hx]
    exact this
  have d₂ := detCond_reduce T S res s ⟨o.ρ, hρ⟩ hr d₁
  have d₃ : DetCond D T'.t.act (𝟙 _) (res ⟨o.ρ, hρ⟩) := fun τ => by
    rw [LiePull.lieMult_pull _ _ _ _ _ _ n.φ T.t.act _ n.cart n.act,
      LiePull.lieMult_pull _ _ _ _ _ _ n.φ T.t.act _ n.cart n.act, Category.id_comp]
    exact d₂ τ
  let oa : T'.pol.OAct (𝓞 E) :=
    { T'.t.act.toRingAct with
      rosati := fun a _ => ⟨⊤, trivial, by
        obtain ⟨u, hu⟩ := GlobalTheory.NormRos.exists_gen_rosati T'.t.PP.isLB _ _ (T'.t.adj a)
        exact ⟨_, DVR.pullGen_isGen _ _ _ _ hu _⟩⟩ }
  have m₀ : 0 < m := by omega
  have m₂ : 0 < m ^ 2 := pow_pos m₀ 2
  refine ⟨⟨T'.pol, oa, T'.t.prim, res ⟨o.ρ, hρ⟩, by rw [← map_pow, hr, map_neg, map_natCast], d₃, I₃, ‹_›⟩,
    fun r h => congrArg res (Subtype.ext h.symm),
    fun k hk z hz => (e₅ k hk).1.symm.trans (e₄ k hk z (hz.trans (e₁ k hk).1.symm)), ?_⟩
  refine (ThetaPtUp.isThetaPt_iff (P₀ := T.pol) (P := T'.pol) (T := baseOver (Sp κ)) n.cart hL'
    (fun a => congrArg (fun q => q.left) ((e₃ _ a).trans ((e₅ _ m₂).2 a)))
    (fun a => (I₃.onto _ m₂ _).2 ⟨a, rfl⟩) _).2 ?_
  refine isThetaPt_reduce h₁ h₂ T.pol S res hx hy (by omega) (hu m m₀) (ev (m ^ 2)) (fun a => ?_) (fun z hz => ?_) v ?_ hv
  · haveI := T.ab.proper
    apply (preHom_bijective T.t.G S hx).1
    rw [map_pow, map_one]
    exact (congrArg (· ^ m ^ 2) (e₂ _ a)).trans ((I₁.onto _ m₂ _).2 ⟨a, rfl⟩)
  · obtain ⟨a, rfl⟩ := (I₂.onto m m₀ z).1 hz
    refine ⟨a, (congrArg (· ^ m) (e₃ _ a)).trans ?_⟩
    rw [pow_two]
    exact I₂.tower m m m₀ m₀ a
  · exact (ThetaPtUp.isThetaPt_iff (P₀ := T.pol) (P := o.P) (T := baseOver (Sp C)) hφ hL
      (fun a => congrArg (fun q => q.left) ((e₂ _ a).trans ((e₁ _ m₂).2 a)))
      (fun a => (o.I.onto _ m₂ _).2 ⟨a, rfl⟩) _).1 hth
end GlobalTheory.Ex.Specialise
