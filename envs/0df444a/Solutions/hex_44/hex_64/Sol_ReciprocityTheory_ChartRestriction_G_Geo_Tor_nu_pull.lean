-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.nu_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:39:05.959812+00:00
-- url     : https://prove2.me/submissions/d52492a8-0b1e-4aa8-92cf-d2c3599590c0

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm
import Theorems.hex_62.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ratio_const
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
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
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {K₁ : Type} [Fintype K₁] {φ₁ : K₁ → (A.left ⟶ A.left)} {ε₁ : K₁ → ℤ}
    (ν : LB.Gen (LB.LinComb L.L φ₁ ε₁)) (hν : ν.IsGen)
    (hF₁ : ∀ {T : Over S} (y : T ⟶ A) (U : Type) [CommGroup U] (h : (T.left ⟶ A.left) → U), ∏ i, h (y.left ≫ φ₁ i) ^ ε₁ i =
      h y.left * (h y⁻¹.left)⁻¹) {a : ℕ} (f : A ⟶ A) [IsMonHom f] {K₀ : Type} [Fintype K₀]
    {φ₀ : K₀ → (A.left ⟶ A.left)} {ε₀ : K₀ → ℤ} (δ : LB.Gen (LB.LinComb L.L φ₀ ε₀)) (hδ : δ.IsGen)
    (hF₀ : ∀ {T : Over S} (y : T ⟶ A) (U : Type) [CommGroup U] (h : (T.left ⟶ A.left) → U), ∏ i, h (y.left ≫ φ₀ i) ^ ε₀ i =
      h y.left ^ k * (h (y ≫ f).left ^ a)⁻¹) : ∃ κ, ∀ y : T' ⟶ A, val ν y.left z J ^ k =
      κ * (val δ y.left z J * (val δ y⁻¹.left z J)⁻¹ * val ν (y ≫ f).left z J ^ a) := by
  have pw : ∀ (n : ℕ) (y : T' ⊗ A ⟶ A) (U : Type) [CommGroup U] (h : ((T' ⊗ A).left ⟶ A.left) → U),
      ∏ i, h (y.left ≫ φ₁ i) ^ ((n : ℤ) * ε₁ i) = (h y.left * (h y⁻¹.left)⁻¹) ^ n := fun n y U _ h => by
    rw [← hF₁ y U h, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm, zpow_mul, zpow_natCast]
  let P : ∀ (n : ℕ) (y : T' ⊗ A ⟶ A), LB.Gen (LB.LinComb L.L (fun i => y.left ≫ φ₁ i) fun i => (n : ℤ) * ε₁ i) :=
    fun n y => ⟨fun j => (LB.pullGen L.L _ _ ν y.left).s j ^ n⟩
  have vP : ∀ n y (r : T'.left ⟶ _), val (P n y) r z J = val ν (r ≫ y.left) z J ^ n := fun n y r =>
    (map_pow _ _ _).trans (congrArg (· ^ n) (val_pull hJ ν y.left r))
  have gP : ∀ n y, (P n y).IsGen := fun n y => isGen_of_gm _ fun w j j' h h' => (map_pow _ _ _).trans
    ((congrArg (· ^ n) (gen_trans (pullGen_isGen _ _ _ _ hν y.left) (𝟙 _) w h h')).trans ((mul_pow _ _ _).trans
      (congrArg₂ (· * ·) (by
        rw [trF, trF, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ => by rw [mul_comm, zpow_mul, zpow_natCast]) (map_pow _ _ _).symm)))
  have key := fun y => ratio_const hG hA L.isLB (fun U _ h => by
      refine (prod_sum₂ (K := K₀ ⊕ K₀) (K' := K₁) (U := U) _ (prod_sum₂ (K := K₀) (K' := K₀) (U := U) _ (hF₀ (snd T' A) U h)
        (prod_neg _ _ (hF₀ (snd T' A)⁻¹ U h))) (pw a (snd T' A ≫ f) U h)).trans (Eq.trans ?_ (pw k (snd T' A) U h).symm)
      rw [GrpObj.inv_comp]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_pow]
      module) (gP k (snd T' A)) (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ hδ (snd T' A).left)
        (invGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ hδ (snd T' A)⁻¹.left))) (gP a (snd T' A ≫ f))) (𝟙 T') y hJ
  exact ⟨_, fun y => ((vP k _ _).trans (by rw [← Over.comp_left, lift_snd])).symm.trans ((eq_mul_inv_of_mul_eq (key y)).trans
    ((_root_.mul_assoc _ _ _).trans ((mul_comm _ _).trans (congrArg₂ (· * ·) rfl (by
      rw [val_mul hJ, val_mul hJ, val_inv, val_pull hJ, val_pull hJ, vP, ← Over.comp_left, ← Over.comp_left, ← Over.comp_left,
        lift_snd, GrpObj.comp_inv, lift_snd, lift_snd_assoc])))))⟩
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
