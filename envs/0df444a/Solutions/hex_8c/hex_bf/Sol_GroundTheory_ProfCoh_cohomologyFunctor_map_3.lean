-- Prove2me | solution 3 for GroundTheory.ProfCoh.cohomologyFunctor_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:10:43.188319+00:00
-- url     : https://prove2.me/submissions/d1f3ebaa-3520-4123-ad3e-7f3aa2387d16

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
variable (k G)
theorem solution (n : ℕ) {A B : DiscreteRep.{u} k G} (f : A ⟶ B) :
    (cohomologyFunctor k G n).map f = cohomologyMap f.hom n := by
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
  | (try unfold cohomologyFunctor; try unfold map; try unfold cohomologyMap; first | rfl | omega | ring | norm_num | simp_all | grind)
