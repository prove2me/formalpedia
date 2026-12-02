-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.symLift_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:41:39.008963+00:00
-- url     : https://prove2.me/submissions/0680033c-09d9-40fd-ae0d-659f2dcf46c4

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
import Theorems.hex_1c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen_pull
import Theorems.hex_98.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of_pull
import Theorems.hex_15.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_whisk_snd
import Theorems.hex_91.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_transl_whisk
import Theorems.hex_68.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_neg_whisk
import Theorems.hex_c4.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_powGenT
import Theorems.hex_b1.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_symGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable {L : LB A.left} {k : ℤ}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hL : L.IsLB) {T T' : Over S} (σ : T' ⟶ T) {n : ℕ} {x : T ⟶ A} {θ : ThetaGrp A L k T}
    (hθ : SymLift A L k n x θ) (φ' : LB.Gen (thetaLB A L k (σ ≫ θ.pt))) (gφ' : φ'.IsGen)
    (hv : ∀ {Z : Scheme.{0}} (r : Z ⟶ (T' ⊗ A).left) (z : Z) {J : (Z ⟶ A.left) → L.ι}, Good L z J →
      val φ' r z J = val θ.φ (r ≫ (σ ▷ A).left) z J) :
    SymLift A L k n (σ ≫ x) ⟨σ ≫ θ.pt, φ', gφ'⟩ where
  pt_eq := by
    show σ ≫ θ.pt = σ ≫ x
    rw [hθ.pt_eq]
  pow_eq := by
    refine corr_of_val hL fun y J hJ => ?_
    have c := val_corr hJ hθ.pow_eq (σ ▷ A).left
    rw [val_powGenT θ n _ y hJ, val_one] at c
    rw [val_powGenT _ n _ y hJ, val_one, ← c]
    refine Finset.prod_congr rfl fun j₀ _ => ?_
    have m : (𝟙 _ ≫ (translT A ((σ ≫ θ.pt) ^ (j₀ : ℕ))).left) ≫ (σ ▷ A).left =
        (σ ▷ A).left ≫ (translT A (θ.pt ^ (j₀ : ℕ))).left := by
      rw [Category.id_comp, ← MonObj.comp_pow, ← Over.comp_left, ← Over.comp_left, transl_whisk]
    exact (hv _ y hJ).trans (by rw [m])
  sym := by
    obtain ⟨nu, gnu, cnu⟩ := hθ.sym
    have e1 : (σ ▷ A).left ≫ (snd T A).left = (snd T' A).left := by rw [← Over.comp_left, whisk_snd]
    have e2 : (σ ▷ A).left ≫ (snd T A ≫ (GrpObj.inv : A ⟶ A)).left = (snd T' A ≫ (GrpObj.inv : A ⟶ A)).left := by
      rw [← Over.comp_left, ← Category.assoc, whisk_snd]
    have eN : ∀ kk, (![(snd T' A).left, (snd T' A ≫ (GrpObj.inv : A ⟶ A)).left] : Fin 2 → _) kk =
        (σ ▷ A).left ≫ (![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left] : Fin 2 → _) kk := by
      intro kk; fin_cases kk
      · exact e1.symm
      · exact e2.symm
    obtain ⟨nu', gnu', Hnu⟩ := exists_gen_pull (L := L) _ ![k, -k] nu (σ ▷ A).left _ eN
    refine ⟨nu', gnu' gnu, corr_of_val hL fun y J hJ => ?_⟩
    have c := val_corr hJ cnu (σ ▷ A).left
    rw [val_symGen θ nu _ y hJ, val_one] at c
    rw [val_symGen _ nu' _ y hJ, val_one, ← c]
    have m1 : (𝟙 _ ≫ (translT A (σ ≫ θ.pt)⁻¹).left) ≫ (σ ▷ A).left = (σ ▷ A).left ≫ (translT A θ.pt⁻¹).left := by
      rw [Category.id_comp, ← GrpObj.comp_inv, ← Over.comp_left, ← Over.comp_left, transl_whisk]
    have m3 : (𝟙 _ ≫ (negT A T').left) ≫ (σ ▷ A).left = (σ ▷ A).left ≫ (negT A T).left := by
      rw [Category.id_comp, ← Over.comp_left, ← Over.comp_left, neg_whisk]
    have v1 := hv (𝟙 _ ≫ (translT A (σ ≫ θ.pt)⁻¹).left) y hJ
    have v2 := hv (𝟙 _ ≫ (negT A T').left) y hJ
    have v3 := val_of_pull eN Hnu (𝟙 _) y hJ
    have v4 := val_of_pull eN Hnu (𝟙 _ ≫ (translT A (σ ≫ θ.pt)⁻¹).left) y hJ
    rw [m1] at v1 v4
    rw [m3] at v2
    rw [Category.id_comp] at v3
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) v1 v3) (congrArg₂ (· * ·) v2 (congrArg (·⁻¹) v4))
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
