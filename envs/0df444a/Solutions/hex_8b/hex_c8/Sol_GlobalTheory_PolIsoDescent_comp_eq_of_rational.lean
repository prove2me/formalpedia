-- Prove2me | solution 1 for GlobalTheory.PolIsoDescent.comp_eq_of_rational
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:00:52.905289+00:00
-- url     : https://prove2.me/submissions/7ff18d35-912d-4845-a0d3-409d9def27ba

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_37.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfSmoothOfGeometricPoints
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_bc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoExtendOfNormalBase
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_1f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfRigidifiedFaithfullyFlatDescent
import Definitions.hex_56.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsPullbackOfFpqcLeft
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_3f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedAVIsoDescendsOfRationalThreeTorsion
import Theorems.hex_52.hex_71.Thm_GlobalTheory_GenSpread_lbIso_pull_comp
import Theorems.hex_42.hex_4f.Thm_GlobalTheory_PolIsoDescent_charZero_of_hom
import Theorems.hex_bf.hex_1c.Thm_GlobalTheory_PolIsoDescent_eq_of_torsion
import Theorems.hex_d4.hex_97.Thm_GlobalTheory_PolIsoDescent_exists_torsion_of_algClosed
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.PolIsoDescent
open GlobalTheory.GenSpread
theorem solution (hL : Laws) {S U : Scheme.{0}} [IsLocallyNoetherian S] (B B' : PolAV S) {C : Type}
    [Field C] [IsAlgClosed C] [CharZero C] (κ : Sp C ⟶ U) (j : U ⟶ S)
    (rB : ∀ x : Over.mk (κ ≫ j) ⟶ B.A, x ^ 3 = 1 → ∃ x₀ : U ⟶ B.A.left, x.left = κ ≫ x₀)
    (rB' : ∀ x : Over.mk (κ ≫ j) ⟶ B'.A, x ^ 3 = 1 → ∃ x₀ : U ⟶ B'.A.left, x.left = κ ≫ x₀)
    {Q : Over (Sp C)} [GrpObj Q] {f : Q.left ⟶ B.A.left} {f' : Q.left ⟶ B'.A.left}
    (hf : IsGrpPullback Q B.A (κ ≫ j) f) (hf' : IsGrpPullback Q B'.A (κ ≫ j) f')
    (hl : LBIso (B'.L.pull f') (B.L.pull f)) {F : Type} [Field F] [IsAlgClosed F] (x x' : Sp F ⟶ Q.left)
    (e : x ≫ f' = x' ≫ f') (e' : (x ≫ Q.hom) ≫ κ = (x' ≫ Q.hom) ≫ κ) : x ≫ f = x' ≫ f := by
  have := charZero_of_hom (x ≫ Q.hom)
  obtain ⟨W, h, hh, -, hm, hw⟩ := hL.polBaseChange S _ (((x ≫ Q.hom) ≫ κ) ≫ j) B'
  have hp : IsGrpPullback W.A B'.A (((x ≫ Q.hom) ≫ κ) ≫ j) h := ⟨hh, fun T x y x₀ y₀ hx hy => by
    rw [(Over.OverMorphism.ext hx : x₀ = toBase hh.w x), (Over.OverMorphism.ext hy : y₀ = toBase hh.w y), ← hm]
    rfl⟩
  have key : ∀ i : Sp F ⟶ Sp C, (x ≫ Q.hom) ≫ κ = i ≫ κ → ∃ a : W.A.left ⟶ Q.left, a ≫ f' = h ∧
      a ≫ Q.hom = W.A.hom ≫ i ∧ IsGrpPullback W.A B.A (((x ≫ Q.hom) ≫ κ) ≫ j) (a ≫ f) ∧
      LBIso W.L (B.L.pull (a ≫ f)) := fun i hi => by
    have hi' : ((x ≫ Q.hom) ≫ κ) ≫ j = i ≫ κ ≫ j := by rw [hi, Category.assoc]
    have w : h ≫ B'.A.hom = (W.A.hom ≫ i) ≫ κ ≫ j := by rw [hh.w, hi', Category.assoc]
    have a₁ := hf'.1.lift_fst _ _ w
    have a₂ := hf'.1.lift_snd _ _ w
    exact ⟨_, a₁, a₂, ((hf'.cancel (hp.congr hi' a₁.symm) a₂).comp hf).congr hi'.symm rfl,
      (LBIso.symm hw).trans W.isLB (pull_isLB B'.isLB _) (pull_isLB B.isLB _) (lbIso_pull_comp _ a₁.symm rfl hl)⟩
  obtain ⟨a, a₁, a₂, a₃, a₄⟩ := key _ rfl
  obtain ⟨a', a₁', a₂', a₃', a₄'⟩ := key _ e'
  have E : a ≫ f = a' ≫ f := by
    refine eq_of_torsion hL B W a₃ a₃' a₄ a₄' le_rfl (by norm_num) fun y hy => ?_
    have hyw : y.left ≫ W.A.hom = 𝟙 _ := Over.w y
    let ρ : Over.mk ((x ≫ Q.hom) ≫ κ ≫ j) ⟶ Over.mk (𝟙 _ ≫ ((x ≫ Q.hom) ≫ κ) ≫ j) := Over.homMk (𝟙 _) (by simp)
    obtain ⟨z, hz, ez⟩ := exists_torsion_of_algClosed hL.mulN B' (x ≫ Q.hom) (κ ≫ j) (n := 3) (by norm_num)
      (ρ ≫ pushHom hp _ y) (by rw [← MonObj.comp_pow]; erw [← map_pow, hy, map_one, MonObj.comp_one])
    replace ez : y.left ≫ h = (x ≫ Q.hom) ≫ z.left := (Category.id_comp _).symm.trans ez
    obtain ⟨z₀, hz₀⟩ := rB' z hz
    have hzw : z.left ≫ B'.A.hom = 𝟙 _ ≫ κ ≫ j := (Over.w z).trans (Category.id_comp _).symm
    let u : Over.mk (𝟙 (Sp C)) ⟶ Q := Over.homMk (hf'.1.lift z.left (𝟙 _) hzw) (hf'.1.lift_snd _ _ _)
    have u₁ : u.left ≫ f' = z.left := hf'.1.lift_fst _ _ _
    have u₂ : u.left ≫ Q.hom = 𝟙 _ := Over.w u
    let σ : Over.mk (𝟙 _ ≫ κ ≫ j) ⟶ Over.mk (κ ≫ j) := Over.homMk (𝟙 _) rfl
    let σ' : Over.mk (κ ≫ j) ⟶ Over.mk (𝟙 _ ≫ κ ≫ j) := Over.homMk (𝟙 _) (by simp)
    have hu : u ^ 3 = 1 := by
      have inj : Function.Injective (pushHom hf' (Over.mk (𝟙 _))) := fun p q h => Over.OverMorphism.ext
        (hf'.1.hom_ext (congrArg (fun m => m.left) h) (by rw [Over.w, Over.w]))
      have : pushHom hf' _ u = σ ≫ z := Over.OverMorphism.ext (u₁.trans (Category.id_comp _).symm)
      apply inj
      rw [map_pow, this, ← MonObj.comp_pow, hz, MonObj.comp_one, map_one]
    obtain ⟨v₀, hv₀⟩ := rB (σ' ≫ pushHom hf _ u)
      (by rw [← MonObj.comp_pow]; erw [← map_pow, hu, map_one, MonObj.comp_one])
    replace hv₀ : u.left ≫ f = κ ≫ v₀ := (Category.id_comp _).symm.trans hv₀
    have fin : ∀ (i : Sp F ⟶ Sp C) (b : W.A.left ⟶ Q.left), (x ≫ Q.hom) ≫ κ = i ≫ κ → b ≫ f' = h →
        b ≫ Q.hom = W.A.hom ≫ i → y.left ≫ b ≫ f = (i ≫ κ) ≫ v₀ := fun i b hi b₁ b₂ => by
      have : y.left ≫ b = i ≫ u.left := hf'.1.hom_ext
        (by rw [Category.assoc, b₁, ez, Category.assoc i, u₁, hz₀, ← Category.assoc, hi, Category.assoc])
        (by rw [Category.assoc, b₂, reassoc_of% hyw, Category.assoc, u₂]; exact (Category.comp_id _).symm)
      rw [reassoc_of% this, hv₀, Category.assoc]
    rw [fin _ a rfl a₁ a₂, fin _ a' e' a₁' a₂', e']
  have w : (x ≫ f') ≫ B'.A.hom = 𝟙 _ ≫ ((x ≫ Q.hom) ≫ κ) ≫ j := by simp [hf'.1.w]
  have y₁ := hh.lift_fst _ _ w
  have y₂ := hh.lift_snd _ _ w
  have fin : ∀ (p : Sp F ⟶ Q.left) (b : W.A.left ⟶ Q.left), x ≫ f' = p ≫ f' → b ≫ f' = h →
      b ≫ Q.hom = W.A.hom ≫ p ≫ Q.hom → p = hh.lift _ _ w ≫ b := fun p b hp b₁ b₂ => hf'.1.hom_ext
    (by rw [Category.assoc, b₁, y₁, hp]) (by rw [Category.assoc, b₂, reassoc_of% y₂])
  rw [fin x' a' e a₁' a₂', Category.assoc, ← E, ← Category.assoc, ← fin x a rfl a₁ a₂]
