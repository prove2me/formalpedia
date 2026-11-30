-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.toSSetObjEquiv_map_op_naturality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:59:33.617698+00:00
-- url     : https://prove2.me/submissions/1f108afe-8d32-4983-b351-ce501df0306a

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Mathlib
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (X : TopCat.{0}) (n m : ℕ)
    (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋m⦌ : SimplexCategory))) :
    (TopCat.toSSetObjEquiv X (Opposite.op (⦋n⦌ : SimplexCategory)))
        ((TopCat.toSSet.obj X).map g.op σ)
      = (TopCat.toSSetObjEquiv X (Opposite.op (⦋m⦌ : SimplexCategory)) σ).comp
          (SimplexCategory.toTop₀.map g).hom := by
  apply ContinuousMap.ext
  intro x
  rfl
end SphereOddDegree.AffineBarycentricSubdivision
