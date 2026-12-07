-- Prove2me | solution 2 for GroundTheory.ProfCoh.shapiroMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:00:55.488723+00:00
-- url     : https://prove2.me/submissions/4f320504-caa7-4f98-8a46-5f46e6c14a5d

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_25.hex_f6.Def_GroundTheory_ProfiniteCohomology_CoinducedModules
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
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
open CategoryTheory Topology
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] (U : OpenSubgroup G) (B : Rep.{u} k (U : Subgroup G)) [IsDiscreteRep B]
theorem solution (n : ℕ) :
    shapiroMap U B n = cohomologyMapAlong (U : Subgroup G).subtype
      (continuous_subgroup_subtype _) (coindEvalOne (U : Subgroup G) B) n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
