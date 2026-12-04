-- Prove2me | solution 1 for GlobalTheory.BoxExpansion.isoRel_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:43:27.129262+00:00
-- url     : https://prove2.me/submissions/cb7def6c-0b2f-4f93-8067-01d597b57ad7

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Theorems.hex_b7.hex_84.Thm_GlobalTheory_BoxExpansion_isoRel_germ
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxExpansion
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange
variable {X X₁ X₂ Y Y' Z Z₁ Z₂ : Scheme.{0}}
variable {L₁ : LB X₁} {L₂ : LB X₂} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {w : LB.Iso (L₁.pull f₁) (L₂.pull f₂)}
  {m : Y' ⟶ Y} {k : ℕ} {g₁ : Z₁ ⟶ X₁} {h₁ : Y' ⟶ Z₁}
  {a : LB.Sec (LB.LinComb L₁ (K := Fin 1) (fun _ => g₁) (fun _ => (k : ℤ)))} {g₂ : Z₂ ⟶ X₂} {h₂ : Y' ⟶ Z₂}
  {b : LB.Sec (LB.LinComb L₂ (K := Fin 1) (fun _ => g₂) (fun _ => (k : ℤ)))}
namespace GlobalTheory.BoxExpansion
theorem _root_.solution (hL₁ : L₁.IsLB) (hL₂ : L₂.IsLB) (e₁ : h₁ ≫ g₁ = m ≫ f₁) (e₂ : h₂ ≫ g₂ = m ≫ f₂)
    (H : ∀ (y : Y') J₁ J₂, Good L₁ y J₁ → Good L₂ y J₂ → sval b h₂ y J₂ =
      (pw w m y (J₁ (m ≫ f₁)) (J₂ (m ≫ f₂)) ^ k).val * sval a h₁ y J₁) :
    GeneratorPullback.IsoRelM L₁ L₂ f₁ f₂ w m k g₁ h₁ a g₂ h₂ b := by
  refine ⟨e₁, e₂, ?_⟩
  rintro ⟨p₂, p₁⟩ j₁ j₂ q₁ q₂
  obtain rfl : j₁ = fun _ => p₁ PUnit.unit := funext fun i => (congrArg j₁ (Subsingleton.elim i 0)).trans q₁
  obtain rfl : j₂ = fun _ => p₂ PUnit.unit := funext fun i => (congrArg j₂ (Subsingleton.elim i 0)).trans q₂
  refine fn_ext fun y hy => ?_
  obtain ⟨k₁, k₂⟩ := isoRel_germ (w := w) (a := a) (b := b) (𝟙 _) y (p₁ PUnit.unit) (p₂ PUnit.unit) hy
  obtain ⟨J₁, hJ₁, c₁⟩ := exists_good L₁ hL₁ y (fun _ : Unit => m ≫ f₁) (fun _ => p₁ PUnit.unit) (fun _ _ _ => rfl)
    (fun _ => (mem_pull (F := f₁) (x := m y)).1 hy.1.1.2)
  obtain ⟨J₂, hJ₂, c₂⟩ := exists_good L₂ hL₂ y (fun _ : Unit => m ≫ f₂) (fun _ => p₂ PUnit.unit) (fun _ _ _ => rfl)
    (fun _ => (mem_pull (F := f₂) (x := m y)).1 hy.1.1.1)
  have := H y J₁ J₂ hJ₁ hJ₂
  rw [sval_of a _ y J₁ (fun _ => p₁ PUnit.unit) (fun _ => (congrArg J₁ e₁).trans (c₁ ())),
    sval_of b _ y J₂ (fun _ => p₂ PUnit.unit) (fun _ => (congrArg J₂ e₂).trans (c₂ ())), c₁ (), c₂ ()] at this
  simp only [Category.id_comp] at k₁ k₂
  exact k₁.trans (this.trans k₂.symm)
end GlobalTheory.BoxExpansion
