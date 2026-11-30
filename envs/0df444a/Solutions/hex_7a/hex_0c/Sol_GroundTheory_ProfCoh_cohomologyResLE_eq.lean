-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyResLE_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:38:13.007745+00:00
-- url     : https://prove2.me/submissions/d23996f1-d51d-48ff-a154-4c97efca8a12

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_bd.hex_f8.Def_GroundTheory_ProfiniteCohomology_TorsionDualDefs
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs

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
variable (A : Rep.{u} k G)
variable [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution {U V : Subgroup G} (h : V ≤ U) (n : ℕ) :
    cohomologyResLE A h n = cohomologyMapAlong (Subgroup.inclusion h)
      (continuous_subgroup_inclusion h) (resResHom A h) n :=
  rfl
end GroundTheory.ProfCoh
