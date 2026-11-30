-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cohomologyRes_comp_homologyMap_cochainsComplex__9d64af3bbf46
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:28:49.03536+00:00
-- url     : https://prove2.me/submissions/2fc4d3fa-3a92-4b71-a6c1-4ba2c98b35a3

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Theorems.hex_0c.hex_d4.Thm_P2M_GroundTheory_ProfCoh_cohomologyMapAlong_comp_homologyMap_cochainsComplex__10ee7ad3b56e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GroundTheory.ProfCoh.cohomologyMapAlong_comp_homologyMap_cochainsComplexι

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution (S : Subgroup G) (n : ℕ) :
    cohomologyRes A S n ≫
      (HomologicalComplex.homologyMap (cochainsComplexι (Rep.res S.subtype A)) n :
        cohomology (Rep.res S.subtype A) n ⟶ groupCohomology (Rep.res S.subtype A) n) =
      (HomologicalComplex.homologyMap (cochainsComplexι A) n :
        cohomology A n ⟶ groupCohomology A n) ≫ groupCohomology.map S.subtype (𝟙 _) n :=
  cohomologyMapAlong_comp_homologyMap_cochainsComplexι _ _ _ n
end GroundTheory.ProfCoh
