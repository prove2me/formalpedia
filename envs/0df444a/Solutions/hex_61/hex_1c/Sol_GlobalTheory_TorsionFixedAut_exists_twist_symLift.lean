-- Prove2me | solution 1 for GlobalTheory.TorsionFixedAut.exists_twist_symLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:25:22.734577+00:00
-- url     : https://prove2.me/submissions/e01945f3-7cad-4965-89b9-5a54d292253b

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_b6.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_EqIdOfFixesTorsion
import Theorems.hex_10.hex_64.Thm_GlobalTheory_TorsionFixedAut_exists_twist_gen
import Theorems.hex_78.hex_1f.Thm_GlobalTheory_TorsionFixedAut_val_thetaPow
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_TorsionFixedAut_val_symGen
import Theorems.hex_fa.hex_4e.Thm_GlobalTheory_TorsionFixedAut_whisker_translPt
import Theorems.hex_62.hex_89.Thm_GlobalTheory_TorsionFixedAut_whisker_translT
import Theorems.hex_35.hex_57.Thm_GlobalTheory_TorsionFixedAut_whisker_negT
import Theorems.hex_55.hex_37.Thm_GlobalTheory_TorsionFixedAut_translT_translPt
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TorsionFixedAut
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S}
variable (σ : A ⟶ A) (c : LB.Gen (LB.LinComb L (K := Fin 2) ![σ.left, 𝟙 A.left] ![1, -1]))
variable [IsMonHom σ]
namespace GlobalTheory.TorsionFixedAut
theorem _root_.solution [IsCommMonObj A] (hL : L.IsLB) (hc : c.IsGen) {k : ℤ} {n : ℕ} (θ : ThetaGrp A L k T)
    (hn : θ.pt ^ n = 1) (hx : θ.pt ≫ σ = θ.pt) (hθ : SymLift A L k n θ.pt θ) :
    ∃ (t : LB.Gen (thetaLB A L k θ.pt)) (ht : t.IsGen), SymLift A L k n θ.pt ⟨θ.pt, t, ht⟩ ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z) (J), Good L z J →
        thetaVal t r z J =
        thetaVal θ.φ (r ≫ (T ◁ σ).left) z J *
          (val c (r ≫ (snd T A).left) z J ^ k * val c (r ≫ (translPt A θ.pt).left) z J ^ (-k))⁻¹ := by
  obtain ⟨t, ht, hv₀⟩ := exists_twist_gen c hL hc (φ' := ![(snd T A).left, (translPt A θ.pt).left])
    ![(snd T A).left, (translPt A θ.pt).left] (ε := ![k, -k]) (T ◁ σ).left (fun i => by
      fin_cases i
      · exact congrArg (fun q => q.left) (whiskerLeft_snd T σ)
      · exact congrArg (fun q => q.left) (whisker_translPt σ hx)) θ.φ θ.isGen
  have hv : ∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z) (J), Good L z J →
      thetaVal (x := θ.pt) t r z J = thetaVal θ.φ (r ≫ (T ◁ σ).left) z J *
        (val c (r ≫ (snd T A).left) z J ^ k * val c (r ≫ (translPt A θ.pt).left) z J ^ (-k))⁻¹ :=
    fun Z r z J hJ => (hv₀ Z r z J hJ).trans (by rw [Fin.prod_univ_two]; rfl)
  obtain ⟨nu, hnu, hsym⟩ := hθ.sym
  obtain ⟨nu', hnu', hw₀⟩ := exists_twist_gen c hL hc (φ' := ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left])
    ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left] (ε := ![k, -k]) (T ◁ σ).left (fun i => by
      fin_cases i
      · exact congrArg (fun q => q.left) (whiskerLeft_snd T σ)
      · exact congrArg (fun q => q.left) (show T ◁ σ ≫ snd T A ≫ (GrpObj.inv : A ⟶ A) =
          (snd T A ≫ (GrpObj.inv : A ⟶ A)) ≫ σ by simp)) nu hnu
  have hw : ∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z) (J), Good L z J →
      negVal nu' r z J = negVal nu (r ≫ (T ◁ σ).left) z J *
        (val c (r ≫ (snd T A).left) z J ^ k * val c (r ≫ (snd T A ≫ (GrpObj.inv : A ⟶ A)).left) z J ^ (-k))⁻¹ :=
    fun Z r z J hJ => (hw₀ Z r z J hJ).trans (by rw [Fin.prod_univ_two]; rfl)
  have fix : ∀ j : ℕ, (θ.pt ^ j) ≫ σ = θ.pt ^ j := fun j => by rw [MonObj.pow_comp, hx]
  refine ⟨t, ht, ⟨rfl, corr_of_val hL fun y J hJ => ?_, nu', hnu', corr_of_val hL fun y J hJ => ?_⟩, hv⟩
  · have h₀ := val_corr hJ hθ.pow_eq (T ◁ σ).left
    rw [val_one, val_thetaPow θ n _ y hJ] at h₀
    let f : ℕ → ((T ⊗ A).left.presheaf.stalk y)ˣ := fun j => val c (translPt A (θ.pt ^ j)).left y J ^ k
    rw [val_one, val_thetaPow _ n _ y hJ]
    have step : ∀ j : Fin n, thetaVal (x := θ.pt) t
        (𝟙 _ ≫ (translT A (θ.pt ^ (j : ℕ))).left) y J =
        thetaVal θ.φ
          ((T ◁ σ).left ≫ (translT A (θ.pt ^ (j : ℕ))).left) y J * (f (j + 1) / f j) := fun j => by
      rw [hv _ _ y J hJ, Category.id_comp, ← Over.comp_left, ← Over.comp_left, ← Over.comp_left, ← Over.comp_left,
        whisker_translT σ (fix j), translT_translPt, ← pow_succ', translT, lift_snd, zpow_neg, mul_inv, inv_inv,
        div_eq_mul_inv, mul_comm (f _)]
    refine (Finset.prod_congr rfl fun j _ => step j).trans ?_
    rw [Finset.prod_mul_distrib, h₀, _root_.one_mul, Fin.prod_univ_eq_prod_range (fun j => f (j + 1) / f j),
      Finset.prod_range_div]
    simp only [f, hn, pow_zero, div_self']
  · have h₀ := val_corr hJ hsym (T ◁ σ).left
    rw [val_one, val_symGen θ nu _ y hJ] at h₀
    have fixi : θ.pt⁻¹ ≫ σ = θ.pt⁻¹ := by rw [GrpObj.inv_comp, hx]
    have e₁ : translT A θ.pt⁻¹ ≫ translPt A θ.pt = snd T A := by
      rw [translT_translPt, mul_inv_cancel]
      show (fst T A ≫ 1) * snd T A = _
      rw [MonObj.comp_one, _root_.one_mul]
    have e₂ : negT A T ≫ snd T A = snd T A ≫ (GrpObj.inv : A ⟶ A) := lift_snd _ _
    have e₃ : negT A T ≫ translPt A θ.pt = translT A θ.pt⁻¹ ≫ snd T A ≫ (GrpObj.inv : A ⟶ A) := by
      rw [translT, lift_snd_assoc]
      show negT A T ≫ ((fst T A ≫ θ.pt) * snd T A) = ((fst T A ≫ θ.pt⁻¹) * snd T A)⁻¹
      rw [MonObj.comp_mul, e₂, negT, lift_fst_assoc, mul_inv, GrpObj.comp_inv, inv_inv]
      rfl
    rw [val_one, val_symGen _ nu' _ y hJ]
    dsimp only
    rw [hv _ _ y J hJ, hv _ _ y J hJ, hw _ _ y J hJ, hw _ _ y J hJ]
    simp only [Category.id_comp, ← Over.comp_left] at h₀ ⊢
    rw [whisker_translT σ fixi, whisker_negT σ, e₁, e₂, e₃, ← h₀]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, zpow_neg]
    abel
end GlobalTheory.TorsionFixedAut
