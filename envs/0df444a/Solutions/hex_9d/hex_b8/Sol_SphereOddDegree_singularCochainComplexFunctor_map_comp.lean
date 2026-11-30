-- Prove2me | solution 1 for SphereOddDegree.singularCochainComplexFunctor_map_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:52.166601+00:00
-- url     : https://prove2.me/submissions/e0b19e34-9958-42c6-a31e-c15228df5c8e

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) {X Y Z : TopCat.{0}ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (singularCochainComplexFunctor R M).map (f ≫ g)
      = (singularCochainComplexFunctor R M).map f
          ≫ (singularCochainComplexFunctor R M).map g :=
  (singularCochainComplexFunctor R M).map_comp f g
end SphereOddDegree
