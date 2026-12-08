-- Prove2me | solution 3 for GroundTheory.ProfCoh.cohomologyIsoGroupCohomology_hom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:41:51.468619+00:00
-- url     : https://prove2.me/submissions/78ec3be4-c035-40de-8d2b-6a401bf2c4e4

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold cohomologyIsoGroupCohomology; try unfold cohomologyToGroupCohomology; first | rfl | omega | ring | norm_num | simp_all | grind)
