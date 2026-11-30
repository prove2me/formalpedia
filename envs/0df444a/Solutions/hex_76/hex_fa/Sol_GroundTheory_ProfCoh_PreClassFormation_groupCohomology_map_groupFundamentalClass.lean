-- Prove2me | solution 1 for GroundTheory.ProfCoh.PreClassFormation.groupCohomology_map_groupFundamentalClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:39:04.729269+00:00
-- url     : https://prove2.me/submissions/0ff14737-8427-4dcc-9789-817c288aed9a

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
import Theorems.hex_a4.hex_ab.Thm_P2M_GroundTheory_ProfCoh_cohomologyRes_comp_homologyMap_cochainsComplex__9d64af3bbf46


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
open GroundTheory.ProfCoh.PreClassFormation
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U) [((V : Subgroup G).subgroupOf U).Normal]
include F
omit [CompactSpace G] [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh.PreClassFormation
theorem _root_.solution
    (S : Subgroup (U ⧸ (V : Subgroup G).subgroupOf U)) :
    (groupCohomology.map S.subtype (𝟙 _) 2).hom (F.groupFundamentalClass U V) =
      (cohomologyToGroupCohomology _ 2).hom
        ((cohomologyRes ((Rep.res (U : Subgroup G).subtype C).quotientToInvariants
          ((V : Subgroup G).subgroupOf U)) S 2).hom (F.fundamentalClass U V)) := by
  have h := congrArg (fun φ => ModuleCat.Hom.hom φ (F.fundamentalClass U V))
    (cohomologyRes_comp_homologyMap_cochainsComplexι
      ((Rep.res (U : Subgroup G).subtype C).quotientToInvariants ((V : Subgroup G).subgroupOf U))
      S 2)
  exact h.symm
end GroundTheory.ProfCoh.PreClassFormation
