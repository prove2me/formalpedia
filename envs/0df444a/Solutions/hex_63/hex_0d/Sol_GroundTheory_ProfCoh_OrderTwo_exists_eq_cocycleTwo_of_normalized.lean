-- Prove2me | solution 1 for GroundTheory.ProfCoh.OrderTwo.exists_eq_cocycleTwo_of_normalized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:33:03.954689+00:00
-- url     : https://prove2.me/submissions/73e289ad-fe2b-4535-8c41-aa900664c9f6

import Mathlib
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_5f.hex_6d.Def_GroundTheory_ProfiniteCohomology_RealPlaces_OrderTwo
import Theorems.hex_22.hex_81.Thm_GroundTheory_ProfCoh_OrderTwo_cocycle_two
import Theorems.hex_18.hex_86.Thm_GroundTheory_ProfCoh_OrderTwo_cochainOf_cocycleTwo
import Theorems.hex_0b.hex_b0.Thm_GroundTheory_ProfCoh_cocycles_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory groupCohomology
open GroundTheory.ProfCoh.OrderTwo
variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [DiscreteTopology G] (A : Rep.{0} k G) [IsDiscreteRep A] {c : G}
  (hG : ∀ g : G, g = 1 ∨ g = c) (hc : c ≠ 1)
include hG hc
namespace GroundTheory.ProfCoh.OrderTwo
theorem _root_.solution (z : _root_.GroundTheory.ProfCoh.cocycles A 2)
    (h1 : ∀ g, cochainOf A (cocycleι A 2 z) ![1, g] = 0)
    (h2 : ∀ g, cochainOf A (cocycleι A 2 z) ![g, 1] = 0) :
    ∃ ha : A.ρ c (cochainOf A (cocycleι A 2 z) ![c, c]) = cochainOf A (cocycleι A 2 z) ![c, c],
      z = cocycleTwo A hG hc _ ha := by
  have hcc := mul_self_eq_one hG hc
  have e := cocycle_two A z c c c
  rw [hcc, h1, h2, sub_zero, add_zero, sub_eq_zero] at e
  refine ⟨e, cocycles_ext ?_⟩
  rw [cochainOf_cocycleTwo]
  funext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  rcases hG (v 0) with h0 | h0 <;> rcases hG (v 1) with h1' | h1' <;> rw [h0, h1']
  · rw [h1, cochainTwo_one_left A hc]
  · rw [h1, cochainTwo_one_left A hc]
  · rw [h2, cochainTwo_one_right A hc]
  · rw [cochainTwo_cc]
end GroundTheory.ProfCoh.OrderTwo
