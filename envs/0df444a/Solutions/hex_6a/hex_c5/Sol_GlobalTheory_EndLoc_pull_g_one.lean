-- Prove2me | solution 1 for GlobalTheory.EndLoc.pull_g_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:01:55.471284+00:00
-- url     : https://prove2.me/submissions/d79229c9-19f3-4079-be4a-f506b18ba4c8

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndLoc
variable {S : Scheme.{0}}
attribute [instance] HomFixRep.grpA HomFixRep.grpB
namespace GlobalTheory.EndLoc
theorem _root_.solution {X Y : Scheme.{0}} (L : LB X) (h : ∀ i j, L.g i j = 1) (f : Y ⟶ X) (i j) :
    (L.pull f).g i j = 1 := by
  dsimp only [LB.pull, LB.LinComb]
  erw [Finset.prod_eq_one]
  · rfl
  intro k _
  rw [h, map_one]; erw [map_one]; exact _root_.one_zpow _
end GlobalTheory.EndLoc
