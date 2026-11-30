-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cohomologyInfl_comp_homologyMap_cochainsComplex__b1b551a7bbcd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:28:28.818662+00:00
-- url     : https://prove2.me/submissions/3046b9c4-c1c7-4a1b-84a1-6ca4441d28ee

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
theorem _root_.solution (N : Subgroup G) [N.Normal] (n : ℕ) :
    cohomologyInfl A N n ≫ (HomologicalComplex.homologyMap (cochainsComplexι A) n :
        cohomology A n ⟶ groupCohomology A n) =
      (HomologicalComplex.homologyMap (cochainsComplexι (A.quotientToInvariants N)) n :
        cohomology (A.quotientToInvariants N) n ⟶ groupCohomology (A.quotientToInvariants N) n) ≫
        groupCohomology.map (QuotientGroup.mk' N) (Rep.ofHom (A.ρ.quotientToInvariants_lift N)) n :=
  cohomologyMapAlong_comp_homologyMap_cochainsComplexι _ _ _ n
end GroundTheory.ProfCoh
