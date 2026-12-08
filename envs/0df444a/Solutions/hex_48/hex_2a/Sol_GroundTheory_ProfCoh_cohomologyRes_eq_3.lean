-- Prove2me | solution 3 for GroundTheory.ProfCoh.cohomologyRes_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:37:08.516813+00:00
-- url     : https://prove2.me/submissions/abce9f96-2a67-4607-aa0d-62dc1b8c2806

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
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
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
theorem solution (S : Subgroup G) (n : ℕ) :
    cohomologyRes A S n = cohomologyMapAlong S.subtype (continuous_subgroup_subtype S) (𝟙 _) n := by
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
  | (try unfold cohomologyRes; try unfold cohomologyMapAlong; try unfold S.subtype; first | rfl | omega | ring | norm_num | simp_all | grind)
