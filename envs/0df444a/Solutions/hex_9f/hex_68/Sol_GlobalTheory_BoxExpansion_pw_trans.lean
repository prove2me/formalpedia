-- Prove2me | solution 1 for GlobalTheory.BoxExpansion.pw_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:56:15.257968+00:00
-- url     : https://prove2.me/submissions/e50624ba-055f-4f40-a45b-6048b953e4ee

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Theorems.hex_29.hex_fb.Thm_GlobalTheory_BoxExpansion_iso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
namespace GlobalTheory.BoxExpansion
theorem _root_.solution {L₁ : LB X₁} {L₂ : LB X₂} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {w : LB.Iso (L₁.pull f₁) (L₂.pull f₂)}
    (hw : w.IsGen) (r : Z ⟶ Y) (z : Z) {j₁ j₁' : L₁.ι} {j₂ j₂' : L₂.ι} (h₁ : f₁ (r z) ∈ L₁.U j₁)
    (h₁' : f₁ (r z) ∈ L₁.U j₁') (h₂ : f₂ (r z) ∈ L₂.U j₂) (h₂' : f₂ (r z) ∈ L₂.U j₂') :
    pw w r z j₁ j₂ = gm (r ≫ f₂) z _ (L₂.g j₂ j₂') * (gm (r ≫ f₁) z _ (L₁.g j₁ j₁'))⁻¹ * pw w r z j₁' j₂' := by
  have := iso_trans hw r z (fun _ => j₂) (fun _ => j₂') (fun _ => j₁) (fun _ => j₁') (mem_pull.2 h₂) (mem_pull.2 h₂')
    (mem_pull.2 h₁) (mem_pull.2 h₁')
  rw [gm_pull_g L₂ f₂ r z _ _ (mem_pull.2 h₂) (mem_pull.2 h₂'),
    gm_pull_g L₁ f₁ r z _ _ (mem_pull.2 h₁) (mem_pull.2 h₁')] at this
  exact this
end GlobalTheory.BoxExpansion
