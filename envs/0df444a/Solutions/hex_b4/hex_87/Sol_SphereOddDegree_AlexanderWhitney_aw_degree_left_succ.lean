-- Prove2me | solution 1 for SphereOddDegree.AlexanderWhitney.aw_degree_left_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:34.517414+00:00
-- url     : https://prove2.me/submissions/b72f8598-ed2d-4cad-9306-0f523ba2aa9c

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree.AlexanderWhitney
theorem _root_.solution (p q : ℕ) : p + 1 + q = p + q + 1 := by omega
end SphereOddDegree.AlexanderWhitney
