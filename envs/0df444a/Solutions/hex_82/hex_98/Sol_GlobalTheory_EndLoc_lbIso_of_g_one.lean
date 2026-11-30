-- Prove2me | solution 1 for GlobalTheory.EndLoc.lbIso_of_g_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:01:52.660175+00:00
-- url     : https://prove2.me/submissions/f39984a5-c5dc-4d0c-ae91-3987162aa3ff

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
theorem _root_.solution {X : Scheme.{0}} (L M : LB X) (hL : ∀ i j, L.g i j = 1) (hM : ∀ i j, M.g i j = 1) :
    LBIso L M := by
  refine ⟨⟨fun _ => 1⟩, fun i j => ?_⟩
  have : (LB.div M L).g i j = 1 := by
    simp only [LB.div, hL, hM, map_one, inv_one, _root_.mul_one]; rfl
  rw [this, map_one, map_one, _root_.mul_one]
end GlobalTheory.EndLoc
