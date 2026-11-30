-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_H1_subgroupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:45:45.055136+00:00
-- url     : https://prove2.me/submissions/88e2a566-e88f-4baf-b7b5-6e28198bf16d

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite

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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u} k G) [IsDiscreteRep A] {U V : Subgroup G} (hU : IsOpen (U : Set G))
  (hV : IsOpen (V : Set G)) (hVU : V ≤ U) [(V.subgroupOf U).Normal]
omit [CompactSpace G] [TotallyDisconnectedSpace G] [(V.subgroupOf U).Normal]
include hVU
namespace GroundTheory.ProfCoh
theorem _root_.solution (h1 : IsZero (cohomology (Rep.res V.subtype A) 1)) :
    IsZero (cohomology (Rep.res (V.subgroupOf U).subtype (Rep.res U.subtype A)) 1) :=
  h1.of_iso (asIso (cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe hVU).symm.toMonoidHom
    (continuous_subgroupOfEquivOfLe_symm hVU) (resSubgroupOfHom hVU A) 1))
end GroundTheory.ProfCoh
