-- Prove2me | solution 1 for SphereOddDegree.cochainCast_eval_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:39:41.611678+00:00
-- url     : https://prove2.me/submissions/0d554729-1da4-42b2-89b2-6bca0db9351a

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Theorems.hex_ce.hex_06.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_right_succ


set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (R : Type) [CommRing R] (X : TopCat.{0}) (p q : ℕ)
    (χ : singularCochainGroup R X (p + (q + 1))) (σ : singularSimplices X (p + q + 1)) :
    cochainEval (p + q + 1) (cochainCast (aw_degree_right_succ p q) χ) σ
      = cochainEval (p + (q + 1)) χ σ :=
  rfl
end SphereOddDegree
