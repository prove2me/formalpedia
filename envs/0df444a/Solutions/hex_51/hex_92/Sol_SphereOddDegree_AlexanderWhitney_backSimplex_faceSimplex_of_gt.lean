-- Prove2me | solution 1 for SphereOddDegree.AlexanderWhitney.backSimplex_faceSimplex_of_gt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:16:09.975136+00:00
-- url     : https://prove2.me/submissions/2f36f1dc-c1a3-4da2-9591-389686776c26

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Theorems.hex_1e.hex_16.Thm_P2M_SphereOddDegree_AlexanderWhitney_backFace_comp___of_gt_11ced5ae054b

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree.AlexanderWhitney
theorem _root_.solution (X : TopCat.{0}) (p q : ℕ) (k : Fin (p + q + 2))
    (hk : p < k.val)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    backSimplex X p q (faceSimplex X (p + q) k σ)
      = faceSimplex X q (⟨k.val - p, by have := k.isLt; omega⟩ : Fin (q + 2))
          (backSimplex X p (q + 1) σ) := by
  unfold backSimplex faceSimplex
  rw [← FunctorToTypes.map_comp_apply, ← op_comp, backFace_comp_δ_of_gt p q k hk,
    op_comp, FunctorToTypes.map_comp_apply]
end SphereOddDegree.AlexanderWhitney
