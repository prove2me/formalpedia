-- Prove2me | solution 1 for GlobalTheory.Points.exists_le_preimage_of_iSup_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:13:10.463333+00:00
-- url     : https://prove2.me/submissions/63156771-d4f8-4026-97c8-38f3fbbafcb8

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
variable {C : Type} [CommRing C] {X Y : Scheme.{0}}
variable [IsLocalRing C]
namespace GlobalTheory.Points
theorem _root_.solution (x : Sp C ⟶ X) {ι : Sort*} {U : ι → X.Opens} (hU : iSup U = ⊤) :
    ∃ i, ⊤ ≤ x ⁻¹ᵁ U i := by
  have h : x (IsLocalRing.closedPoint C) ∈ iSup U := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 h
  exact ⟨i, (le_preimage_iff x _).2 hi⟩
end GlobalTheory.Points
