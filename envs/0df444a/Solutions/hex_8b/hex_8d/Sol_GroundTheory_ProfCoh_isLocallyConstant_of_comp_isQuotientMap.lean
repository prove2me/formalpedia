-- Prove2me | solution 1 for GroundTheory.ProfCoh.isLocallyConstant_of_comp_isQuotientMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:56:47.025168+00:00
-- url     : https://prove2.me/submissions/1b313c6c-0774-4c00-b4a0-d496d948dca3

import Mathlib
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne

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
open CategoryTheory Limits groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
omit [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {q : X → Y} (hq : Topology.IsQuotientMap q) {f : Y → Z}
    (hf : IsLocallyConstant (f ∘ q)) : IsLocallyConstant f := fun S =>
  hq.isOpen_preimage.mp (hf S)
end GroundTheory.ProfCoh
