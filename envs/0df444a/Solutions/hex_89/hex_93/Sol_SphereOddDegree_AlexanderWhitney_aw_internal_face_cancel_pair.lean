-- Prove2me | solution 1 for SphereOddDegree.AlexanderWhitney.aw_internal_face_cancel_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:15:57.300766+00:00
-- url     : https://prove2.me/submissions/542b19c5-0401-4a87-9900-9244ac7a83e1

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Theorems.hex_98.hex_d8.Thm_SphereOddDegree_AlexanderWhitney_aw_endpoint_front
import Theorems.hex_6a.hex_76.Thm_SphereOddDegree_AlexanderWhitney_aw_endpoint_back

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree.AlexanderWhitney
theorem _root_.solution (p q : ℕ) :
    (SimplexCategory.δ (Fin.last (p + 1)) ≫ frontFace (p + 1) q ≫ awCastLeft p q
        = frontFace p (q + 1))
      ∧ (SimplexCategory.δ 0 ≫ backFace p (q + 1)
          = backFace (p + 1) q ≫ awCastLeft p q) :=
  ⟨aw_endpoint_front p q, aw_endpoint_back p q⟩
end SphereOddDegree.AlexanderWhitney
