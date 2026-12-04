-- Prove2me | solution 1 for GroundTheory.ProfCoh.summandMap_comp_coindFixedEval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:08:12.824763+00:00
-- url     : https://prove2.me/submissions/b988d967-5154-4033-8f4b-ddf4979930d1

import Mathlib
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed
import Definitions.hex_ac.hex_37.Def_GroundTheory_ProfiniteCohomology_NotDvdSuperIndexIffMap
import Definitions.hex_33.hex_02.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Subgroup
import Theorems.hex_18.hex_39.Thm_GroundTheory_ProfCoh_summandFun_one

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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
variable {k : Type u} [CommRing k] {H V : Subgroup G} [hVn : V.Normal] {A : Rep.{u} k H}
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (hfix : ∀ h : H, (h : G) ∈ V → ∀ a : A, A.ρ h a = a) :
    summandMap hfix ≫ coindFixedEval H V A = 𝟙 A := by
  ext a
  exact summandFun_one hfix a
end GroundTheory.ProfCoh
