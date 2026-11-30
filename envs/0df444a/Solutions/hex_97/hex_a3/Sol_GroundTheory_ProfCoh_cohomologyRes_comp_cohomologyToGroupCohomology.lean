-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyRes_comp_cohomologyToGroupCohomology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:39:12.660127+00:00
-- url     : https://prove2.me/submissions/00db328f-3028-4fdb-9a98-b7d125a9df3f

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution (S : Subgroup G) (n : ℕ) :
    cohomologyRes A S n ≫ cohomologyToGroupCohomology (Rep.res S.subtype A) n =
      cohomologyToGroupCohomology A n ≫ groupCohomology.map S.subtype (𝟙 _) n :=
  cohomologyRes_comp_homologyMap_cochainsComplexι A S n
end GroundTheory.ProfCoh
