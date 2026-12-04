-- Prove2me | solution 1 for GroundTheory.ProfCoh.cdp_closedSubgroup_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:47:31.897866+00:00
-- url     : https://prove2.me/submissions/368f3f6e-fbf2-4e41-a0c6-dd90ef280821

import Mathlib
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed
import Definitions.hex_ac.hex_37.Def_GroundTheory_ProfiniteCohomology_NotDvdSuperIndexIffMap
import Definitions.hex_33.hex_02.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Subgroup
import Theorems.hex_06.hex_af.Thm_GroundTheory_ProfCoh_cdp_le_cdp_closedSubgroup
import Theorems.hex_aa.hex_b5.Thm_GroundTheory_ProfCoh_cdp_closedSubgroup_le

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
namespace GroundTheory.ProfCoh
theorem _root_.solution {p : ℕ} (hp : p.Prime) {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hdvd : ¬ Supernatural.ofNat p ∣ superIndex H) : cdp p H = cdp p G :=
  le_antisymm (cdp_closedSubgroup_le hp hH) (cdp_le_cdp_closedSubgroup hp hH hdvd)
end GroundTheory.ProfCoh
