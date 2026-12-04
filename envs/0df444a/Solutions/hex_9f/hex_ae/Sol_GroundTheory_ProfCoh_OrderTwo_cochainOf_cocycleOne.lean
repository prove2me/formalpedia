-- Prove2me | solution 1 for GroundTheory.ProfCoh.OrderTwo.cochainOf_cocycleOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:16:13.354159+00:00
-- url     : https://prove2.me/submissions/7c94df92-634e-41eb-96c1-8c1b02b09741

import Mathlib
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_5f.hex_6d.Def_GroundTheory_ProfiniteCohomology_RealPlaces_OrderTwo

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
namespace GroundTheory.ProfCoh.OrderTwo
theorem _root_.solution (α : A) (hα : α + A.ρ c α = 0) :
    cochainOf A (cocycleι A 1 (cocycleOne A hG hc α hα)) = cochainOne A α :=
  congrArg (cochainOf A) ((cochainsComplex A).i_cyclesMk _ _ _ _)
end GroundTheory.ProfCoh.OrderTwo
