-- Prove2me | solution 1 for GlobalTheory.Points.range_comp_of_isOpenImmersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:03:45.324055+00:00
-- url     : https://prove2.me/submissions/9b7c97a6-119c-45cc-877b-ab7a20d81ec5

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {C : Type} [CommRing C] {X Y Z : Scheme.{0}}
variable [TopologicalSpace C]
omit [TopologicalSpace C]
namespace GlobalTheory.Points
theorem _root_.solution (j : X ⟶ Y) [IsOpenImmersion j] :
    Set.range (fun x : Sp C ⟶ X => x ≫ j) = {y | ⊤ ≤ y ⁻¹ᵁ j.opensRange} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ z _
    exact ⟨x z, rfl⟩
  · intro hy
    exact ⟨IsOpenImmersion.lift j y (by rintro _ ⟨z, rfl⟩; exact hy (x := z) trivial),
      IsOpenImmersion.lift_fac _ _ _⟩
end GlobalTheory.Points
