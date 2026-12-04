-- Prove2me | solution 1 for GlobalTheory.BoxExpansion.isoRel_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:43:20.516886+00:00
-- url     : https://prove2.me/submissions/60d6fa80-5e50-4c48-9309-a8c82fc2f716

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
theorem _root_.solution (H : GeneratorPullback.IsoRelM L₁ L₂ f₁ f₂ w m k g₁ h₁ a g₂ h₂ b) (r : Z ⟶ Y') (z : Z) {J₁ J₂}
    (hJ₁ : Good L₁ z J₁) (hJ₂ : Good L₂ z J₂) :
    sval b (r ≫ h₂) z J₂ =
      (pw w (r ≫ m) z (J₁ ((r ≫ m) ≫ f₁)) (J₂ ((r ≫ m) ≫ f₂)) ^ k).val * sval a (r ≫ h₁) z J₁ := by
  obtain ⟨e₁, e₂, H⟩ := H
  have c₁ : (r ≫ h₁) ≫ g₁ = (r ≫ m) ≫ f₁ := by rw [Category.assoc, e₁, Category.assoc]
  have c₂ : (r ≫ h₂) ≫ g₂ = (r ≫ m) ≫ f₂ := by rw [Category.assoc, e₂, Category.assoc]
  rw [sval_of a _ z J₁ (fun _ => J₁ ((r ≫ m) ≫ f₁)) (fun _ => congrArg J₁ c₁),
    sval_of b _ z J₂ (fun _ => J₂ ((r ≫ m) ≫ f₂)) (fun _ => congrArg J₂ c₂)]
  have hz : r z ∈ GeneratorPullback.isoW L₁ L₂ f₁ f₂ m g₁ h₁ g₂ h₂ (fun _ => J₂ ((r ≫ m) ≫ f₂), fun _ => J₁ ((r ≫ m) ≫ f₁))
      (fun _ => J₁ ((r ≫ m) ≫ f₁)) (fun _ => J₂ ((r ≫ m) ≫ f₂)) :=
    ⟨⟨⟨mem_pull.2 (hJ₂ ((r ≫ m) ≫ f₂)), mem_pull.2 (hJ₁ ((r ≫ m) ≫ f₁))⟩,
      Set.mem_iInter.2 fun _ => by have := hJ₁ ((r ≫ h₁) ≫ g₁); rw [congrArg J₁ c₁] at this; exact this⟩,
      Set.mem_iInter.2 fun _ => by have := hJ₂ ((r ≫ h₂) ≫ g₂); rw [congrArg J₂ c₂] at this; exact this⟩
  obtain ⟨k₁, k₂⟩ := isoRel_germ (w := w) (a := a) (b := b) r z _ _ hz
  exact k₁.symm.trans ((congrArg (gs r z _) (H (fun _ => J₂ ((r ≫ m) ≫ f₂), fun _ => J₁ ((r ≫ m) ≫ f₁)) _ _ rfl
    rfl)).trans k₂)
end GlobalTheory.BoxExpansion
