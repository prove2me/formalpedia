-- Prove2me | solution 1 for SphereOddDegree.AlexanderWhitney.awCastLeft_val
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:50:23.567948+00:00
-- url     : https://prove2.me/submissions/dad45cb7-5275-4222-8f0d-8da35f4a9ef2

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree.AlexanderWhitney
theorem _root_.solution (p q : ℕ) (x : Fin (p + 1 + q + 1)) :
    (((awCastLeft p q).toOrderHom x : Fin (p + q + 1 + 1)) : ℕ) = x.val := by
  rw [awCastLeft, SimplexCategory.eqToHom_toOrderHom (awDegLeft p q)]; rfl
end SphereOddDegree.AlexanderWhitney
