-- Prove2me | solution 1 for PositivityTheory.JLift.redIsMor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:46:22.816794+00:00
-- url     : https://prove2.me/submissions/7f7292e9-27c0-443a-b8eb-e8d796011d06

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_3f.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianLifting_02f7672a419648e7
import Definitions.hex_68.hex_9a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIdealLifts_IsSqIdeal
import Theorems.hex_aa.hex_be.Thm_GlobalTheory_Cris_IsMor_of_dividedPowersZeroIdeal
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id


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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open PositivityTheory PositivityTheory.JLift
variable {R : Type} [CommRing R] {I : Ideal R} {X₀ : Scheme.{0}}
variable {κ : DividedPowers I} {s₀ : X₀ ⟶ Sp R} {X : Over (Sp R)} {i : X₀ ⟶ X.left}
namespace PositivityTheory.JLift
theorem _root_.solution (κ : DividedPowers I) (w : i ≫ X.hom = s₀) :
    IsMor (dp0 R) (X.hom ≫ 𝟙 _) κ s₀ (RingHom.id R) i :=
  IsMor.of_dividedPowersZeroIdeal κ (by rw [GlobalTheory.Cris.spMap_id, Category.comp_id, Category.comp_id, w])
end PositivityTheory.JLift
