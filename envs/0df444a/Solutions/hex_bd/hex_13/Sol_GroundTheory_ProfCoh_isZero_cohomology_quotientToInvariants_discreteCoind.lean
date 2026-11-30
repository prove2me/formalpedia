-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_cohomology_quotientToInvariants_discreteCoind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:56:47.985484+00:00
-- url     : https://prove2.me/submissions/f136dbd6-b93a-44a7-be2f-0b42ca9baf3d

import Mathlib
import Definitions.hex_ae.hex_c2.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Section
import Definitions.hex_8b.hex_fc.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_Acyclic
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Theorems.hex_a1.hex_1d.Thm_GroundTheory_ProfCoh_isZero_cohomology_discreteCoind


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
open CategoryTheory Filter Topology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (X : Type u) [AddCommGroup X] [Module k X]
variable (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    Limits.IsZero (cohomology ((discreteCoind k G X).quotientToInvariants N) (n + 1)) :=
  (isZero_cohomology_discreteCoind k (G ⧸ N) X n).of_iso
    (cohomologyIsoOfIso (quotientToInvariantsDiscreteCoindIso X N) (n + 1))
end GroundTheory.ProfCoh
