-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__cocycleOne_eq_zero_iff_5e35c772561d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:36:12.828716+00:00
-- url     : https://prove2.me/submissions/4194d989-9c2b-41cd-9961-244350f79bd2

import Mathlib
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_5f.hex_6d.Def_GroundTheory_ProfiniteCohomology_RealPlaces_OrderTwo
import Theorems.hex_70.hex_b4.Thm_P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__one_eq_zero_iff_a5109da9701e
import Theorems.hex_9f.hex_ae.Thm_GroundTheory_ProfCoh_OrderTwo_cochainOf_cocycleOne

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
include hG
namespace GroundTheory.ProfCoh.OrderTwo
theorem _root_.solution (α : A) (hα : α + A.ρ c α = 0) :
    cohomologyπ A 1 (cocycleOne A hG hc α hα) = 0 ↔ ∃ m : A, α = A.ρ c m - m := by
  rw [cohomologyπ_one_eq_zero_iff, cochainOf_cocycleOne]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, (cochainOne_c A hc α).symm.trans (hm c)⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, fun g => ?_⟩
    rcases hG g with rfl | rfl
    · rw [cochainOne_one, map_one, Module.End.one_apply, sub_self]
    · exact cochainOne_c A hc _
end GroundTheory.ProfCoh.OrderTwo
