-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.symLift_geo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:59:14.04838+00:00
-- url     : https://prove2.me/submissions/8ed3255a-9bc8-42a2-b064-a5fcb63a9a3e

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
import Theorems.hex_c0.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_pow_f
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_62.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ratio_const
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} {T T' : Over S} (σ : T' ⟶ T) (z : T'.left)
  (J : (T'.left ⟶ A.left) → L.L.ι)
variable {σ z J} (hJ : Good L.L z J) {k : ℕ} {x x' : T ⟶ A} {g g' : Th (T' ⟶ A) (T'.left.presheaf.stalk z)ˣ}
include hJ
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {K₁ : Type} [Fintype K₁] {φ₁ : K₁ → (A.left ⟶ A.left)}
    {ε₁ : K₁ → ℤ} (ν : LB.Gen (LB.LinComb L.L φ₁ ε₁)) (hν : ν.IsGen)
    (hF₁ : ∀ {T : Over S} (y : T ⟶ A) (U : Type) [CommGroup U] (h : (T.left ⟶ A.left) → U), ∏ i, h (y.left ≫ φ₁ i) ^ ε₁ i =
      h y.left * (h y⁻¹.left)⁻¹) {kz : ℤ} (hk : kz = k) {n : ℕ} {W : ThetaGrp A L.L kz T} (h : SymLift A L.L kz n x W)
    (hn : x ^ n = 1) : IsGeo σ z J k x ⟨σ ≫ x, fun y => val (L := L.L) (φ := ![(snd T A).left, (translPt A W.pt).left])
      (ε := ![kz, -kz]) W.φ (lift σ y).left z J⟩ ∧ Th.Sym (fun y => val ν y.left z J ^ k) n ⟨σ ≫ x, fun y =>
      val (L := L.L) (φ := ![(snd T A).left, (translPt A W.pt).left]) (ε := ![kz, -kz]) W.φ (lift σ y).left z J⟩ := by
  subst hk
  obtain rfl := h.pt_eq
  refine ⟨⟨rfl, Fin 2, inferInstance, _, _, W.φ, W.isGen, fun U _ h => ?_, fun _ => rfl⟩, Th.ext ?_ (funext fun y => ?_), fun y => ?_⟩
  · rw [Fin.prod_univ_two]
    show h _ ^ (k : ℤ) * h _ ^ (-(k : ℤ)) = _
    rw [zpow_neg, zpow_natCast, zpow_natCast]; rfl
  · exact (Th.theta_pow_x _ _).trans ((MonObj.comp_pow _ _ _).symm.trans (by rw [hn, MonObj.comp_one]; rfl))
  · have e := (val_corr hJ h.pow_eq (lift σ y).left).trans (val_one _)
    have hz := hJ.mem (powφ A W.pt n) (lift σ y).left
    rw [Th.pow_f, ← Fin.prod_univ_eq_prod_range (fun j => val (L := L.L) (φ := ![(snd T A).left, (translPt A W.pt).left])
      (ε := ![(k : ℤ), -(k : ℤ)]) W.φ (lift σ (y * (σ ≫ W.pt) ^ j)).left z J)]
    refine Eq.trans (Finset.prod_congr rfl fun j _ => ?_) ((map_prod _ _ _).symm.trans e)
    refine Eq.trans ?_ ((gm_res _ z _ hz _).trans (val_pull hJ W.φ (translT A (W.pt ^ (j : ℕ))).left (lift σ y).left)).symm
    rw [← Over.comp_left, lift_transl, mul_comm, MonObj.comp_pow]
  · obtain ⟨mu, hmu, hs⟩ := h.sym
    have e := (val_corr hJ hs (lift σ y).left).trans (val_one _)
    have t₁ : (lift σ y).left ≫ (translT A W.pt⁻¹).left = (lift σ (y * (σ ≫ W.pt)⁻¹)).left := by
      rw [← Over.comp_left, lift_transl, mul_comm, GrpObj.comp_inv]
    have t₂ : (lift σ y).left ≫ (negT A T).left = (lift σ y⁻¹).left := by
      rw [← Over.comp_left, negT, comp_lift, lift_fst, lift_snd_assoc]; rfl
    have e' := ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
      ((val_pull hJ _ _ _).trans (congrArg (val _ · z J) t₁)) rfl)) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
      ((val_pull hJ _ _ _).trans (congrArg (val _ · z J) t₂)) ((val_inv _ _).trans (congrArg (·⁻¹)
      ((val_pull hJ _ _ _).trans (congrArg (val _ · z J) t₁)))))))).symm.trans e
    let P : LB.Gen (LB.LinComb L.L (fun i => (snd T A).left ≫ φ₁ i) fun i => (k : ℤ) * ε₁ i) :=
      ⟨fun j => (LB.pullGen L.L _ _ ν (snd T A).left).s j ^ k⟩
    have vP : ∀ y : T' ⟶ A, val P (lift σ y).left z J = val ν y.left z J ^ k := fun y =>
      (map_pow _ _ _).trans (congrArg (· ^ k) ((val_pull hJ ν _ _).trans (by rw [← Over.comp_left, lift_snd])))
    have gP : P.IsGen := isGen_of_gm _ fun w j j' h h' => (map_pow _ _ _).trans
      ((congrArg (· ^ k) (gen_trans (pullGen_isGen _ _ _ _ hν _) (𝟙 _) w h h')).trans ((mul_pow _ _ _).trans
        (congrArg₂ (· * ·) (by
          rw [trF, trF, ← Finset.prod_pow]
          exact Finset.prod_congr rfl fun i _ => by rw [mul_comm, zpow_mul, zpow_natCast]) (map_pow _ _ _).symm)))
    have r := fun y => ratio_const hG hA L.isLB (φ := ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left])
      (ε := ![(k : ℤ), -(k : ℤ)]) (fun U _ h => by
        have := hF₁ (snd T A) U h
        rw [Fin.prod_univ_two]
        refine (Finset.prod_congr rfl fun i _ => by rw [mul_comm, zpow_mul, zpow_natCast]).trans
          ((Finset.prod_pow _ _ _).trans ?_)
        rw [this, mul_pow, inv_pow]
        show _ = h _ ^ (k : ℤ) * h _ ^ (-(k : ℤ))
        rw [zpow_neg, zpow_natCast, zpow_natCast]; rfl) hmu gP σ y hJ
    have r₁ := congrArg Additive.ofMul (r y)
    have r₂ := congrArg Additive.ofMul (r (y * (σ ≫ W.pt)⁻¹))
    have r₃ := congrArg Additive.ofMul e'
    apply Additive.ofMul.injective
    simp only [vP, ofMul_mul, ofMul_inv, ofMul_one] at r₁ r₂ r₃ ⊢
    linear_combination (norm := abel) r₃ - r₁ + r₂
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
