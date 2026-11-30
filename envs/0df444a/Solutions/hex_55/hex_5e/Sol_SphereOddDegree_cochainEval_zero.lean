-- Prove2me | solution 1 for SphereOddDegree.cochainEval_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:43:13.620831+00:00
-- url     : https://prove2.me/submissions/6f7271a9-8c31-4db8-8dc2-477d15ce7906

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (τ : singularSimplices Z p) :
    cochainEval p (0 : singularCochainGroup R Z p) τ = 0 := rfl
end SphereOddDegree
