-- Prove2me | solution 1 for GlobalTheory.LiftPoint.ext_of_spMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:13:22.67894+00:00
-- url     : https://prove2.me/submissions/c07cfe9c-bbf1-432c-b330-163d0ce254b8

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Definitions.hex_30.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueLiftCoordsLocalSubring
import Theorems.hex_36.hex_e0.Thm_GlobalTheory_Points_ext_of_valR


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.LiftPoint
open GlobalTheory.Points GlobalTheory.AmpleSpan GlobalTheory.Specialise
variable {A K : Type} [CommRing A] [CommRing K] {j : A →+* K} {X Y : Scheme.{0}} {f : X ⟶ Y} {H : LB X}
  {I : Type} {t : I → LB.Sec H}
namespace GlobalTheory.LiftPoint
theorem _root_.solution [IsAffine Y] (hj : Function.Injective j) {ξ ξ' : Sp A ⟶ Y}
    (h : spMap j ≫ ξ = spMap j ≫ ξ') : ξ = ξ' :=
  ext_of_valR (isAffineOpen_top Y) (le_preimage_top _) (le_preimage_top _) fun g => hj (by
    rw [← valR_spMap_comp j ξ ⊤ (le_preimage_top _), ← valR_spMap_comp j ξ' ⊤ (le_preimage_top _), h])
end GlobalTheory.LiftPoint
