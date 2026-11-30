-- Prove2me | solution 1 for SphereOddDegree.AlexanderWhitney.frontSimplex_faceSimplex_of_gt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:16:08.520792+00:00
-- url     : https://prove2.me/submissions/8338fc55-e03f-42f2-ba8b-50d5a511c8b2

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Theorems.hex_01.hex_c3.Thm_P2M_SphereOddDegree_AlexanderWhitney_frontFace_comp___of_gt_c94353ff5c73

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree.AlexanderWhitney
theorem _root_.solution (X : TopCat.{0}) (p q : ℕ) (k : Fin (p + q + 2))
    (hk : p < k.val)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    frontSimplex X p q (faceSimplex X (p + q) k σ) = frontSimplex X p (q + 1) σ := by
  unfold frontSimplex faceSimplex
  rw [← FunctorToTypes.map_comp_apply, ← op_comp, frontFace_comp_δ_of_gt p q k hk]
end SphereOddDegree.AlexanderWhitney
