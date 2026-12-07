-- Prove2me | solution 2 for GroundTheory.ProfCoh.cohomologyIsoGroupCohomology_hom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:09:07.880921+00:00
-- url     : https://prove2.me/submissions/610d9797-d667-46e5-9300-3d1ba8643759

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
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
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
theorem solution [DiscreteTopology G] (n : ℕ) :
    (cohomologyIsoGroupCohomology A n).hom = cohomologyToGroupCohomology A n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
