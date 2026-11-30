-- Prove2me | solution 1 for SphereOddDegree.frontSimplex_faceSimplex_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:40:46.34805+00:00
-- url     : https://prove2.me/submissions/4838899d-a159-48c7-bbfe-a11cc643a2aa

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Theorems.hex_98.hex_d8.Thm_SphereOddDegree_AlexanderWhitney_aw_endpoint_front


set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    faceSimplex X p (Fin.last (p + 1)) (frontSimplex X (p + 1) q (awCastSimplex X p q σ))
      = frontSimplex X p (q + 1) σ := by
  unfold frontSimplex faceSimplex awCastSimplex
  rw [← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp_apply, ← op_comp,
    Category.assoc, aw_endpoint_front p q]
end SphereOddDegree
