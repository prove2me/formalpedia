-- Prove2me | solution 1 for GlobalTheory.BoxExpansion.isoRel_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:37:35.583434+00:00
-- url     : https://prove2.me/submissions/6a94fcea-a5b2-4777-8a46-241b37a16c7f

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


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
theorem _root_.solution (r : Z ⟶ Y') (z : Z) (j₁ : L₁.ι) (j₂ : L₂.ι)
    (hz : r z ∈ GeneratorPullback.isoW L₁ L₂ f₁ f₂ m g₁ h₁ g₂ h₂ (fun _ => j₂, fun _ => j₁) (fun _ => j₁) (fun _ => j₂)) :
    gs r z _ ((Y'.presheaf.map (homOfLE (inf_le_right :
        GeneratorPullback.isoW L₁ L₂ f₁ f₂ m g₁ h₁ g₂ h₂ (fun _ => j₂, fun _ => j₁) (fun _ => j₁) (fun _ => j₂) ≤
          h₂ ⁻¹ᵁ LB.wchart L₂ (fun _ : Fin 1 => g₂) (fun _ => j₂))).op).hom ((h₂.app _).hom (b.f (fun _ => j₂)))) =
      gs (r ≫ h₂) z (LB.wchart L₂ (fun _ : Fin 1 => g₂) (fun _ => j₂)) (b.f (fun _ => j₂)) ∧
    gs r z _ ((res (inf_le_left.trans inf_le_left :
          GeneratorPullback.isoW L₁ L₂ f₁ f₂ m g₁ h₁ g₂ h₂ (fun _ => j₂, fun _ => j₁) (fun _ => j₁) (fun _ => j₂) ≤
            m ⁻¹ᵁ (LB.div (L₂.pull f₂) (L₁.pull f₁)).U (fun _ => j₂, fun _ => j₁))
          (pullU m _ (w.s (fun _ => j₂, fun _ => j₁)))).val ^ k *
      (Y'.presheaf.map (homOfLE (inf_le_left.trans inf_le_right :
        GeneratorPullback.isoW L₁ L₂ f₁ f₂ m g₁ h₁ g₂ h₂ (fun _ => j₂, fun _ => j₁) (fun _ => j₁) (fun _ => j₂) ≤
          h₁ ⁻¹ᵁ LB.wchart L₁ (fun _ : Fin 1 => g₁) (fun _ => j₁))).op).hom ((h₁.app _).hom (a.f (fun _ => j₁)))) =
      (pw w (r ≫ m) z j₁ j₂ ^ k).val *
        gs (r ≫ h₁) z (LB.wchart L₁ (fun _ : Fin 1 => g₁) (fun _ => j₁)) (a.f (fun _ => j₁)) := by
  refine ⟨(gs_res r z _ hz _).trans (gs_pull r _ z _ hz.2 _), (gs_mul r z _ hz _ _).trans
    (congrArg₂ (· * ·) ?_ ((gs_res r z _ hz _).trans (gs_pull r _ z _ hz.1.2 _)))⟩
  rw [← Units.val_pow_eq_pow_val, gs_unit r z _ hz, map_pow]
  exact congrArg (fun u => (u ^ k).val) ((gm_res r z _ hz _).trans (gm_pull r m z ((L₂.pull f₂).U (fun _ => j₂) ⊓ (L₁.pull f₁).U (fun _ => j₁)) hz.1.1 _))
end GlobalTheory.BoxExpansion
