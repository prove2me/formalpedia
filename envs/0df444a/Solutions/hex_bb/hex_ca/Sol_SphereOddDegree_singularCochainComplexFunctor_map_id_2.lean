-- Prove2me | solution 2 for SphereOddDegree.singularCochainComplexFunctor_map_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:52:45.80669+00:00
-- url     : https://prove2.me/submissions/9749c5a5-c7c2-42d9-a422-7c445d585879

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (X : TopCat.{0}ᵒᵖ) :
    (singularCochainComplexFunctor R M).map (𝟙 X) = 𝟙 _ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
