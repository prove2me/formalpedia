-- Prove2me | solution 1 for GroundTheory.ProfCoh.PreClassFormation.cohomologyInflQuot_two_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:55:17.047463+00:00
-- url     : https://prove2.me/submissions/5c836c82-9042-4dd5-ac62-0ece7bb86846

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
import Theorems.hex_4e.hex_9c.Thm_GroundTheory_ProfCoh_cohomologyInfl_two_injective_of_open
import Theorems.hex_c9.hex_08.Thm_GroundTheory_ProfCoh_cohomologyInflQuot_eq
import Theorems.hex_14.hex_8a.Thm_GroundTheory_ProfCoh_isIso_cohomologyMapAlong_quotPreimageEquiv
import Theorems.hex_bd.hex_33.Thm_GroundTheory_ProfCoh_le_quotPreimage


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
variable (S : Subgroup (U ⧸ (V : Subgroup G).subgroupOf U))
include hVU
namespace GroundTheory.ProfCoh.PreClassFormation
theorem _root_.solution : Function.Injective (cohomologyInflQuot C S 2).hom := by
  have hVW : (V : Subgroup G) ≤ quotPreimageOpen hVU S :=
    le_quotPreimage (show (V : Subgroup G) ≤ U from hVU) S
  rw [cohomologyInflQuot_eq C (show (V : Subgroup G) ≤ U from hVU) S 2, ModuleCat.hom_comp]
  have := isIso_cohomologyMapAlong_quotPreimageEquiv C V.isOpen
    (show (V : Subgroup G) ≤ U from hVU) S 2
  exact (cohomologyInfl_two_injective_of_open C (quotPreimageOpen hVU S).isOpen V.isOpen hVW
    (F.isZero_H1_open_subgroups V)).comp ((ModuleCat.mono_iff_injective _).1 inferInstance)
end GroundTheory.ProfCoh.PreClassFormation
