-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsGeo.pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:25:13.55403+00:00
-- url     : https://prove2.me/submissions/4d5fbd58-54df-44be-809a-d5afbd45f0b4

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
namespace IsGeo
theorem _root_.solution {a : ℕ} (f : A ⟶ A) [IsMonHom f] (h : IsGeo σ z J a (x ≫ f) g) {K₀ : Type} [Fintype K₀]
    {φ₀ : K₀ → (A.left ⟶ A.left)} {ε₀ : K₀ → ℤ} (δ : LB.Gen (LB.LinComb L.L φ₀ ε₀)) (hδ : δ.IsGen)
    (hF₀ : ∀ {T : Over S} (y : T ⟶ A) (U : Type) [CommGroup U] (h : (T.left ⟶ A.left) → U), ∏ i, h (y.left ≫ φ₀ i) ^ ε₀ i =
      h y.left ^ k * (h (y ≫ f).left ^ a)⁻¹) :
    IsGeo σ z J k x (g.pull (MonoidHom.mk' (· ≫ f) fun p q => MonObj.mul_comp p q f) (fun y => val δ y.left z J) (σ ≫ x)) := by
  obtain ⟨e, K, _, φ, ε, u, hu, hF, v⟩ := h
  let n : T ⊗ A ⟶ T ⊗ A := lift (fst T A) (snd T A ≫ f)
  refine ⟨rfl, _, inferInstance, _, _, LB.mulGen L.L _ _ _ _ (LB.mulGen L.L _ _ _ _ (LB.pullGen L.L _ _ δ (snd T A).left)
    (LB.pullGen L.L _ _ u n.left)) (LB.invGen L.L _ _ (LB.pullGen L.L _ _ δ ((fst T A ≫ x) * snd T A).left)),
    mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ hδ _) (pullGen_isGen _ _ _ _ hu _))
      (invGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ hδ _)), fun U _ h => ?_, fun y => ?_⟩
  · refine (prod_sum₂ (K := K₀ ⊕ K) (K' := K₀) (U := U) _ (prod_sum₂ (K := K₀) (K' := K) (U := U) _ (hF₀ _ U h)
      (hF U fun q => h (n.left ≫ q))) (prod_neg _ _ (hF₀ _ U h))).trans ?_
    simp only [← Over.comp_left, MonObj.comp_mul, MonObj.mul_comp, n, lift_snd, lift_fst_assoc, Category.assoc]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · rw [val_mul hJ, val_mul hJ, val_inv, val_pull hJ, val_pull hJ, val_pull hJ, ← Over.comp_left, ← Over.comp_left,
      ← Over.comp_left, lift_snd, MonObj.comp_mul, lift_fst_assoc, lift_snd, comp_lift, lift_fst, lift_snd_assoc, v, mul_comm (σ ≫ x)]
    rfl
end IsGeo
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
