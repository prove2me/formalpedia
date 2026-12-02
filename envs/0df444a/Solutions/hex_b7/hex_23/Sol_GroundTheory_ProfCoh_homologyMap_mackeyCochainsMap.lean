-- Prove2me | solution 1 for GroundTheory.ProfCoh.homologyMap_mackeyCochainsMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:08:48.975593+00:00
-- url     : https://prove2.me/submissions/eb2c138b-16d4-4830-891d-551e91039a63

import Mathlib
import Definitions.hex_01.hex_9b.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_Cohomology
import Definitions.hex_f4.hex_6e.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConjHomotopy
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_a4.hex_ef.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_Homotopy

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
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  (V : OpenSubgroup G) (ι : H →ₜ* G) (N : Rep.{u} k (V : Subgroup G)) [IsDiscreteRep N]
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : G) (n : ℕ) :
    HomologicalComplex.homologyMap (mackeyCochainsMap V ι N x) n = mackeyCohomologyMap V ι N x n := by
  rw [mackeyCochainsMap, HomologicalComplex.homologyMap_comp]
  rfl
end GroundTheory.ProfCoh
