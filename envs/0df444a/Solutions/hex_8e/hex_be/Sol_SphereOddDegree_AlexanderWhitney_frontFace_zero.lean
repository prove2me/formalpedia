-- Prove2me | solution 1 for SphereOddDegree.AlexanderWhitney.frontFace_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:26.870148+00:00
-- url     : https://prove2.me/submissions/7a8beb79-4eac-4fb8-a7a5-203938e5e24a

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree.AlexanderWhitney
theorem _root_.solution (p q : ℕ) : ((frontFace p q).toOrderHom 0 : ℕ) = 0 := rfl
end SphereOddDegree.AlexanderWhitney
