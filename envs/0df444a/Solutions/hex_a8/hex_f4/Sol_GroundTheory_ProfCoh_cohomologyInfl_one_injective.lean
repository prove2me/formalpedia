-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyInfl_one_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:55:10.67236+00:00
-- url     : https://prove2.me/submissions/5f89bce4-2f05-4d18-a55b-7ae63a41ed41

import Mathlib
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Theorems.hex_d5.hex_b7.Thm_GroundTheory_ProfCoh_cohomologyToGroupCohomology_one_injective
import Theorems.hex_6c.hex_8c.Thm_GroundTheory_ProfCoh_map_cohomologyToGroupCohomology_apply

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
namespace GroundTheory.ProfCoh
theorem _root_.solution : Function.Injective (cohomologyInfl A N 1).hom := by
  intro y y' hyy'
  have hinj : Function.Injective (H1InfRes A N).f.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  exact cohomologyToGroupCohomology_one_injective _ (hinj
    ((map_cohomologyToGroupCohomology_apply A N 1 y).trans ((congrArg _ hyy').trans
      (map_cohomologyToGroupCohomology_apply A N 1 y').symm)))
end GroundTheory.ProfCoh
