-- Prove2me | solution 1 for SphereOddDegree.singularCohomologyFunctor_map_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:41.558613+00:00
-- url     : https://prove2.me/submissions/6473bb6e-0607-4334-adf9-518af15d78d2

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) {X Y : TopCat.{0}ᵒᵖ} {f g : X ⟶ Y}
    (h : f = g) :
    (singularCohomologyFunctor R M n).map f
      = (singularCohomologyFunctor R M n).map g := by
  rw [h]
end SphereOddDegree
