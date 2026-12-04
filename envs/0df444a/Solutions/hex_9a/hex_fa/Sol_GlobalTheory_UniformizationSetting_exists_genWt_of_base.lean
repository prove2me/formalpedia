-- Prove2me | solution 1 for GlobalTheory.UniformizationSetting.exists_genWt_of_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:59:35.568714+00:00
-- url     : https://prove2.me/submissions/37822fad-8327-4831-b346-67134130a489

import Mathlib
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_1a.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_AlgebraLevelSetting
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenCubicUnitEqOne
import Definitions.hex_57.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTower
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianAndTqOfIsGt
import Definitions.hex_f6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MumfordTowerRepWtMulAdd
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_b5.hex_89.Thm_GlobalTheory_UU_flatGen_isGen
import Theorems.hex_23.hex_0f.Thm_GlobalTheory_UU_isWt_unflatGen
import Theorems.hex_4a.hex_dd.Thm_GlobalTheory_UU_unflatGen_isGen
import Theorems.hex_be.hex_5b.Thm_GlobalTheory_UU_val_flatGen
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (SymTriv Level Step FormalTorus Lv pr torus_w)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UniformizationSetting
variable {S A Y₁ Y₂ : Scheme.{0}} {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X] {i : splitTorus S X ⟶ G}
  {L : LB A}
namespace GlobalTheory.UniformizationSetting
theorem _root_.solution (hL : L.IsLB) {F₁ : G.left ⟶ Y₁} {F₂ : G.left ⟶ Y₂}
    (h₁ : ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (g : Z ⟶ G), ((t ≫ i) * g).left ≫ F₁ = g.left ≫ F₁)
    (h₂ : ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (g : Z ⟶ G), ((t ≫ i) * g).left ≫ F₂ = g.left ≫ F₂)
    {K₁ K₂ K₀ : Type} [Fintype K₁] [Fintype K₂] [Fintype K₀] {φ₁ : K₁ → (Y₁ ⟶ A)} {ε₁ : K₁ → ℤ}
    {φ₂ : K₂ → (Y₂ ⟶ A)} {ε₂ : K₂ → ℤ} {φ₀ : K₀ → (S ⟶ A)} {ε₀ : K₀ → ℤ}
    (hw : ∃ w : LB.Gen (LB.LinComb L φ₀ ε₀), w.IsGen)
    (hs : ∀ (U : Type) [CommGroup U] (f : (G.left ⟶ A) → U),
      (∏ k, f (F₁ ≫ φ₁ k) ^ ε₁ k) * ∏ k, f (G.hom ≫ φ₀ k) ^ ε₀ k = ∏ k, f (F₂ ≫ φ₂ k) ^ ε₂ k) {χ : X}
    (h : ∃ u : LB.Gen ((LB.LinComb L φ₁ ε₁).pull F₁), u.IsGen ∧ ∀ j, IsWt i _ (u.s j).val χ) :
    ∃ u : LB.Gen ((LB.LinComb L φ₂ ε₂).pull F₂), u.IsGen ∧ ∀ j, IsWt i _ (u.s j).val χ := by
  obtain ⟨w, hw⟩ := hw
  obtain ⟨u, hu, hχ⟩ := h
  obtain ⟨v, hv, e⟩ := exists_gen hL (φ' := fun k => F₂ ≫ φ₂ k) (ε' := ε₂)
    (fun U _ f => (Fintype.prod_sum_type _).trans (hs U f))
    (LB.mulGen L _ _ _ _ (flatGen u) (LB.pullGen L _ _ w G.hom))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (flatGen_isGen hu) (DVR.pullGen_isGen _ _ _ _ hw _))
  refine ⟨unflatGen v, unflatGen_isGen hv, isWt_unflatGen h₂ hL hv fun Z t g z J hJ => ?_⟩
  rw [e _ _ z J hJ, e _ _ z J hJ, val_mul hJ, val_mul hJ, val_pull hJ, val_pull hJ, Over.w, Over.w,
    val_flatGen h₁ hχ t g hJ, _root_.mul_assoc]
end GlobalTheory.UniformizationSetting
