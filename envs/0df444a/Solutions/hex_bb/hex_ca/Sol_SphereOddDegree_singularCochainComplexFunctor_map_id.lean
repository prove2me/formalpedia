-- Prove2me | solution 1 for SphereOddDegree.singularCochainComplexFunctor_map_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:52:07.004488+00:00
-- url     : https://prove2.me/submissions/766a749d-5142-4605-8f69-69568de3bb48

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (X : TopCat.{0}ᵒᵖ) :
    (singularCochainComplexFunctor R M).map (𝟙 X) = 𝟙 _ :=
  (singularCochainComplexFunctor R M).map_id X
end SphereOddDegree
