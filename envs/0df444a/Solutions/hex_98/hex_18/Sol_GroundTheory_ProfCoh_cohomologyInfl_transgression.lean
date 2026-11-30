-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyInfl_transgression
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:55:25.576663+00:00
-- url     : https://prove2.me/submissions/b9c94a45-fffe-4ea1-9544-ba4caad2dcb0

import Mathlib
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
import Definitions.hex_4f.hex_85.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm
import Theorems.hex_49.hex_43.Thm_GroundTheory_ProfCoh_cohomologyInfl_tgClass
import Theorems.hex_1b.hex_be.Thm_GroundTheory_ProfCoh_isTransgression_transgression


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
variable [CompactSpace G] [TotallyDisconnectedSpace G] (hN : IsClosed (N : Set G))
include hN
namespace GroundTheory.ProfCoh
theorem _root_.solution (h : cohomologyConjInvariants A N 1) :
    (cohomologyInfl A N 2).hom (transgression A N hN h) = 0 := by
  obtain ⟨z, y, hy, hyc, -, ht⟩ := isTransgression_transgression A N hN h
  rw [← ht]
  exact cohomologyInfl_tgClass z hy hyc
end GroundTheory.ProfCoh
