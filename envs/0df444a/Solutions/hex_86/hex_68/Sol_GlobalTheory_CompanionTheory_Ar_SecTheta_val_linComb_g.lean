-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SecTheta.val_linComb_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:34:33.264971+00:00
-- url     : https://prove2.me/submissions/b15f0476-de8c-4bf9-b8dc-d100348b0336

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
import Theorems.hex_3c.hex_ae.Thm_P2M_GlobalTheory_valAt__comp_7a5ff8fa895a
import Theorems.hex_5e.hex_d2.Thm_P2M_GlobalTheory_valAt__map_238ef0722272
import Theorems.hex_a3.hex_ae.Thm_P2M_GlobalTheory_valAt__units_prod_4b684ea369c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
variable {X Y : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.Ar.SecTheta
theorem _root_.solution (L : LB X) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (y : Sp ℂ ⟶ Y)
    (j j' : K → L.ι) (h : ⊤ ≤ y ⁻¹ᵁ (LB.wchart L φ j ⊓ LB.wchart L φ j')) :
    valAt' y (LB.wchart L φ j ⊓ LB.wchart L φ j') ((LB.LinComb L φ (fun _ => 1)).g j j').val =
      ∏ k, valAt' (y ≫ φ k) (L.U (j k) ⊓ L.U (j' k)) (L.g (j k) (j' k)).val := by
  refine (GlobalTheory.valAt'_units_prod y h _ _).trans (Finset.prod_congr rfl fun k _ => ?_)
  rw [zpow_one]
  exact (GlobalTheory.valAt'_map y _ _ h).trans (GlobalTheory.valAt'_comp y (φ k) (L.U (j k) ⊓ L.U (j' k)) (L.g (j k) (j' k)).val)
end GlobalTheory.CompanionTheory.Ar.SecTheta
