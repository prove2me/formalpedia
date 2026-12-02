-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyRes_apply_mem_cohomologyConjInvariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:17:36.658651+00:00
-- url     : https://prove2.me/submissions/8e08a68c-f641-4c26-bc76-41e68fcb1f60

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Theorems.hex_3e.hex_64.Thm_GroundTheory_ProfCoh_cohomologyRes_comp_cohomologyConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GroundTheory.ProfCoh.cohomologyRes_comp_cohomologyConj

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
variable [CompactSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (x : cohomology A n) :
    (cohomologyRes A N n).hom x ∈ cohomologyConjInvariants A N n := fun g => by
  rw [← ModuleCat.comp_apply, cohomologyRes_comp_cohomologyConj]
end GroundTheory.ProfCoh
