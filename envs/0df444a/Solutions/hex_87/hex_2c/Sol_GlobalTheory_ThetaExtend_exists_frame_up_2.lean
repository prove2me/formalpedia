-- Prove2me | solution 2 for GlobalTheory.ThetaExtend.exists_frame_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:07:29.986046+00:00
-- url     : https://prove2.me/submissions/242388ef-0dc4-4d4b-a129-b366034f59e8

import Mathlib
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniversalBasisMoveBaseChange
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsTorsFrameOfSymLift
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedFibreThroughIso
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_c9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoThrough
import Theorems.hex_4b.hex_d0.Thm_GlobalTheory_ThetaExtend_exists_gen_root
import Theorems.hex_cf.hex_b7.Thm_GlobalTheory_ThetaExtend_gen_ext
import Theorems.hex_1c.hex_b9.Thm_GlobalTheory_ThetaExtend_gen_eq_of_section
import Theorems.hex_40.hex_8c.Thm_GlobalTheory_ConstFam_exists_gen_through
import Theorems.hex_74.hex_45.Thm_GlobalTheory_FrameMove_base_comm
import Theorems.hex_e7.hex_70.Thm_GlobalTheory_FrameMove_comp_mulA
import Theorems.hex_e7.hex_89.Thm_GlobalTheory_FrameMove_eSec_mulA
import Theorems.hex_d4.hex_ad.Thm_GlobalTheory_FrameMove_pow_comm
import Theorems.hex_49.hex_db.Thm_GlobalTheory_FrameMove_val_rigT
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_da.hex_54.Thm_GlobalTheory_ThetaGeom_val_rigT
import Theorems.hex_a9.hex_e5.Thm_GlobalTheory_ThetaReal_NormMul_rigT_isGen
import Theorems.hex_6f.hex_d6.Thm_GlobalTheory_TorsFrame_eSec_hom
import Theorems.hex_70.hex_a0.Thm_GlobalTheory_TorsFrame_eSec_mulA
import Theorems.hex_2d.hex_a2.Thm_GlobalTheory_TorsFrame_exists_norm
import Theorems.hex_88.hex_83.Thm_GlobalTheory_TorsFrame_one_left
import Theorems.hex_79.hex_12.Thm_GlobalTheory_TorsFrame_val_rigT
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_23.hex_11.Thm_P2M_GlobalTheory_UT_CoefBasic_exists_good__0c0484e460d1
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaExtend
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam GlobalTheory.GlobalLift
open FrameMove
namespace GlobalTheory.ThetaExtend
theorem _root_.solution (hLaw : Laws) {S S₀ : Scheme.{0}} [IsLocallyNoetherian S] {T : Over S} {T₀ : Over S₀}
    [IsIntegral T.left] [GlobalTheory.IsNormalScheme T.left] [Subsingleton T₀.left] {f : S₀ ⟶ S} {h : T₀.left ⟶ T.left}
    (y : T₀.left) (hg : ∀ V : T.left.Opens, (V : Set T.left).Nonempty → h y ∈ V)
    (hf : ∀ t : T₀.left.presheaf.stalk y, ∃ a b : Γ(T.left, ⊤), b ≠ 0 ∧ t * gs h y ⊤ b = gs h y ⊤ a)
    [IsDomain (T₀.left.presheaf.stalk y)] {P : PolAV S} {P₀ : PolAV S₀} {φ : P₀.A.left ⟶ P.A.left}
    (gp : IsGrpPullback P₀.A P.A f φ) {w : LB.Iso P₀.L (P.L.pull φ)} (hw : w.IsGen)
    {rig : LB.Gen (P.L.pull (eSec P.A))} {rig₀ : LB.Gen (P₀.L.pull (eSec P₀.A))} (hrig : rig.IsGen)
    (hr : GenThrough w (fun _ : PUnit => eSec P₀.A) (fun _ : PUnit => eSec P.A) (fun _ => 1) rig₀ rig f)
    {x : T ⟶ P.A} {x₀ : T₀ ⟶ P₀.A} (hx : x₀.left ≫ φ = h ≫ x.left) {n : ℕ} (hn : n ≠ 0)
    (hxn : x ^ n = 1) {τ₀} (H : IsTorsFrame P₀ rig₀ n x₀ τ₀) :
    ∃ τ, IsTorsFrame P rig n x τ ∧
      GenThrough w (fun _ : Fin 1 => x₀.left) (fun _ : Fin 1 => x.left) (fun _ => 1) τ₀ τ h := by
  have zp : ∀ {U : Type} [CommGroup U] (u : U), u ^ ((n : ℤ) ^ 2) = u ^ (n ^ 2) := fun u => by
    rw [← Nat.cast_pow, zpow_natCast]
  have hr' : ∀ (Z : Scheme.{0}) (r : Z ⟶ (𝟙_ (Over S₀)).left) (z : Z) J J', Good P.L z J → Good P₀.L z J' →
      rval rig (r ≫ f) z J = wVal w z J J' (r ≫ eSec P₀.A) * rval rig₀ r z J' := fun Z r z J J' hJ hJ' =>
    (hr Z r z J J' hJ hJ').trans (congrArg (· * _) ((Fintype.prod_unique _).trans (zpow_one _)))
  obtain ⟨hn₀, hτ₀, α₀, hα₀, hN₀, hc₀⟩ := H
  obtain ⟨α₁, h₁⟩ := hLaw.mulPull S P n
  obtain ⟨α, hα, vα⟩ := TorsFrame.exists_norm P.isLB hrig h₁
  obtain ⟨α', hα', Hα⟩ := exists_gen_through (φ' := ![𝟙 P₀.A.left, (mulA P₀.A n).left]) (h := φ) hw P.isLB P₀.isLB
    (fun k => by
      fin_cases k
      · exact (Category.id_comp _).trans (Category.comp_id _).symm
      · exact pow_comm gp (x := 𝟙 P.A) (x' := 𝟙 P₀.A) (h := φ)
          ((Category.id_comp _).trans (Category.comp_id _).symm) n) α hα
  have Hα' : ∀ (Z : Scheme.{0}) (r : Z ⟶ P₀.A.left) (z : Z) J J', Good P.L z J → Good P₀.L z J' →
      val α (r ≫ φ) z J = wVal w z J J' r ^ (n ^ 2) * (wVal w z J J' (r ≫ (mulA P₀.A n).left))⁻¹ *
        val α' r z J' := fun Z r z J J' hJ hJ' => by
    rw [Hα Z r z J J' hJ hJ', Fin.prod_univ_two, ← zpow_natCast]
    simp
  obtain rfl : α' = α₀ := gen_eq_of_section P₀.isLB P₀.A.hom (eSec P₀.A) TorsFrame.eSec_hom
    (hLaw.globalFns _ _ P₀.isAb).2 hα' hα₀ fun Z r z J' hJ' => by
      obtain ⟨J, hJ⟩ := exists_good' P.isLB z
      have a : val α₀ (r ≫ eSec P₀.A) z J' = rval rig₀ r z J' ^ ((n : ℤ) ^ 2) * (rval rig₀ r z J')⁻¹ :=
        (val_pull hJ' α₀ (eSec P₀.A) r).symm.trans ((val_corr hJ' hN₀ r).trans ((val_mul hJ' _ _ _).trans
          (congrArg₂ (· * ·) (map_zpow _ _ _) (val_inv _ _))))
      have b := Hα' _ (r ≫ eSec P₀.A) z J J' hJ hJ'
      have c := hr' _ r z J J' hJ hJ'
      have d : val α ((r ≫ f) ≫ eSec P.A) z J = rval rig (r ≫ f) z J ^ (n ^ 2) * (rval rig (r ≫ f) z J)⁻¹ :=
        vα _ _ z J hJ
      have e : (r ≫ eSec P₀.A) ≫ φ = (r ≫ f) ≫ eSec P.A := by
        rw [Category.assoc, Category.assoc]
        exact congrArg _ (PolBaseChange.eSec_comm gp)
      rw [e, d, c, Category.assoc r _ (mulA P₀.A n).left, eSec_mulA] at b
      rw [a, zp]
      apply Additive.ofMul.injective
      replace b := congrArg Additive.ofMul b
      simp only [ofMul_mul, ofMul_inv, ofMul_pow] at b ⊢
      linear_combination (norm := module) -b
  obtain ⟨β, hβ, vβ⟩ := exists_gen P.isLB (φ' := fun _ : Fin 1 => x.left) (ε' := fun _ => ((n ^ 2 : ℕ) : ℤ))
    (fun U _ h => by
      simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Fintype.prod_unique, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, comp_mulA, hxn, TorsFrame.one_left, Category.comp_id]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow]
      module)
    (LB.mulGen P.L _ _ _ _ (LB.pullGen P.L _ _ α x.left) (rigT P.A P.L rig T 1))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.pullGen_isGen _ _ _ _ hα _) (ThetaReal.NormMul.rigT_isGen hrig 1))
  obtain ⟨J, hJ⟩ := exists_good' P.isLB y
  obtain ⟨J', hJ'⟩ := exists_good' P₀.isLB y
  obtain ⟨τ, hτ, v₁, v₂⟩ := exists_gen_root hg hf P.isLB x.left (pow_ne_zero 2 hn) β hβ hJ
    (wVal w y J J' x₀.left * val τ₀ (𝟙 _) y J') (by
      have a : val τ₀ (𝟙 _) y J' ^ ((n : ℤ) ^ 2) =
          val α' (𝟙 _ ≫ x₀.left) y J' * rval rig₀ (𝟙 _ ≫ T₀.hom) y J' ^ (1 : ℤ) :=
        (map_zpow _ _ _).symm.trans ((val_corr hJ' hc₀ (𝟙 _)).trans ((val_mul hJ' _ _ _).trans
          (congrArg₂ (· * ·) (val_pull hJ' _ _ _) (val_rigT _ _ _ hJ'))))
      have b := Hα' _ x₀.left y J J' hJ hJ'
      have c : rval rig (T₀.hom ≫ f) y J = wVal w y J J' (1 : T₀ ⟶ P₀.A).left * rval rig₀ T₀.hom y J' :=
        hr' _ T₀.hom y J J' hJ hJ'
      rw [comp_mulA, hn₀, hx] at b
      rw [zp, Category.id_comp, Category.id_comp] at a
      refine Eq.trans ?_ ((vβ _ h y J hJ).trans ((val_mul hJ _ _ _).trans
        (congrArg₂ (· * ·) (val_pull hJ _ _ _) (val_rigT _ _ _ hJ)))).symm
      rw [mul_pow, a, b, base_comm gp hx, c]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow]
      module)
  obtain ⟨τ₁, hτ₁, H₁⟩ := exists_gen_through (φ' := fun _ : Fin 1 => x₀.left) (h := h) hw P.isLB P₀.isLB
    (fun _ => hx) τ hτ
  obtain rfl : τ₁ = τ₀ := gen_ext hτ₁ hτ₀ fun z => by
    obtain rfl : y = z := Subsingleton.elim _ _
    have := H₁ _ (𝟙 _) y J J' hJ hJ'
    rw [Fin.prod_univ_one, zpow_one, Category.id_comp, Category.id_comp] at this
    exact ⟨J', hJ', mul_left_cancel (this.symm.trans v₁)⟩
  refine ⟨τ, ⟨hxn, hτ, α, hα, corr_of_val P.isLB fun z J hJ => ?_, corr_of_val P.isLB fun z J hJ => ?_⟩, H₁⟩
  · refine (val_pull hJ _ _ _).trans ((vα _ _ z J hJ).trans (Eq.symm ((val_mul hJ _ _ _).trans
      (congrArg₂ (· * ·) ((map_zpow _ _ _).trans ?_) (val_inv _ _)))))
    rw [← Nat.cast_pow, zpow_natCast]; rfl
  · refine Eq.trans ?_ ((v₂ _ _ z J).trans (vβ _ _ z J hJ))
    exact (map_zpow _ _ _).trans (by rw [← Nat.cast_pow, zpow_natCast]; rfl)
end GlobalTheory.ThetaExtend
