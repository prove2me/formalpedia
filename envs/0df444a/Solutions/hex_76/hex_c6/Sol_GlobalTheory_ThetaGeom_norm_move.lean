-- Prove2me | solution 1 for GlobalTheory.ThetaGeom.norm_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:40:47.715071+00:00
-- url     : https://prove2.me/submissions/335e494c-cb2d-47e6-b320-6003da888d9b

import Mathlib
import Definitions.hex_4e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormVal
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelLabelledTorsionPoints
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeilPairingLabelledTorsionUniformTestStatement
import Definitions.hex_03.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedFibreThroughIsoStatement
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Theorems.hex_da.hex_54.Thm_GlobalTheory_ThetaGeom_val_rigT
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_49.hex_db.Thm_GlobalTheory_FrameMove_val_rigT
import Theorems.hex_42.hex_57.Thm_GlobalTheory_ThetaPtMove_over_one
import Theorems.hex_05.hex_75.Thm_GlobalTheory_ThetaPtMove_psi_ptSec
import Theorems.hex_05.hex_49.Thm_GlobalTheory_ThetaPtMove_ptSecT_snd
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.UT
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaGeom
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam GlobalTheory.GlobalLift
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
  {L₀ : LB G.left} {L₁ : LB A.left} {w : LB.Iso L₁ (L₀.pull φ)}
include hτ
namespace GlobalTheory.ThetaGeom
theorem _root_.solution (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB) {a : ℤ} {n : ℕ} {rig rig₀}
    (hr : GenThrough w (fun _ : PUnit => eSec A) (fun _ : PUnit => eSec G) (fun _ => 1) rig rig₀ f)
    {α₀ : LB.Gen (LB.LinComb L₀ (K := Fin 2) ![(snd T₀ G).left, (snd T₀ G ^ n).left] ![a, -1])}
    {α : LB.Gen (LB.LinComb L₁ (K := Fin 2) ![(snd T A).left, (snd T A ^ n).left] ![a, -1])}
    (H : ∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z) J J', Good L₀ z J → Good L₁ z J' →
        val α₀ (r ≫ psi hp τ hτ) z J =
          (wVal w z J J' (r ≫ (snd T A).left) ^ a * wVal w z J J' (r ≫ (snd T A ^ n).left) ^ (-1 : ℤ)) * val α r z J')
    (H₀ : LB.Gen.Corr L₀ _ _ _ _ (LB.pullGen L₀ _ _ α₀ (ptSecT G 1).left)
      (LB.mulGen L₀ _ _ _ _ (rigT G L₀ rig₀ T₀ a) (rigT G L₀ rig₀ T₀ (-1)))) :
    LB.Gen.Corr L₁ _ _ _ _ (LB.pullGen L₁ _ _ α (ptSecT A 1).left) (rigT A L₁ rig T (a - 1)) := by
  refine corr_of_val hL₁ fun y J' hJ' => ?_
  obtain ⟨J, hJ⟩ := exists_good' hL₀ y
  have q := val_corr hJ H₀ (𝟙 _ ≫ τ)
  have e₁ : (𝟙 _ ≫ (ptSecT A (1 : T ⟶ A)).left) ≫ (snd T A).left = (𝟙 _ ≫ T.hom) ≫ eSec A := by
    rw [Category.assoc, Category.assoc, ptSecT_snd]; rfl
  have e₂ : (𝟙 _ ≫ (ptSecT A (1 : T ⟶ A)).left) ≫ (snd T A ^ n).left = (𝟙 _ ≫ T.hom) ≫ eSec A := by
    rw [Category.assoc, Category.assoc, ← Over.comp_left, MonObj.comp_pow, ptSecT, lift_snd, one_pow]; rfl
  rw [val_pull hJ, val_mul hJ, val_rigT _ _ _ hJ, val_rigT _ _ _ hJ, Category.assoc,
    ← psi_ptSec hp τ hτ (over_one hp τ hτ), ← Category.assoc, H _ _ _ _ _ hJ hJ', e₁, e₂, Category.assoc (𝟙 _) τ, hτ,
    ← Category.assoc (𝟙 _) T.hom f] at q
  have q₂ := hr _ (𝟙 _ ≫ T.hom) y J J' hJ hJ'
  rw [Fintype.prod_unique, zpow_one] at q₂
  rw [val_pull hJ', val_rigT _ _ _ hJ']
  erw [q₂] at q
  apply Additive.ofMul.injective
  replace q := congrArg Additive.ofMul q
  simp only [ofMul_mul, ofMul_zpow] at q ⊢
  linear_combination (norm := module) q
end GlobalTheory.ThetaGeom
