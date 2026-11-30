-- Prove2me | solution 1 for SphereOddDegree.backSimplex_faceSimplex_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:40:25.509147+00:00
-- url     : https://prove2.me/submissions/a49cae96-d590-4d4d-aad8-e6ed0b5d032f

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Theorems.hex_32.hex_e0.Thm_P2M_SphereOddDegree_AlexanderWhitney_backFace_comp___of_le_6e38df2ff21a


set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (p q : ℕ) (k : Fin (p + q + 2))
    (hk : k.val ≤ p)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    backSimplex X p q (faceSimplex X (p + q) k σ)
      = backSimplex X (p + 1) q (awCastSimplex X p q σ) := by
  unfold backSimplex faceSimplex awCastSimplex
  rw [← Functor.map_comp_apply, ← op_comp, backFace_comp_δ_of_le p q k hk]
  rw [op_comp, Functor.map_comp_apply]
end SphereOddDegree
