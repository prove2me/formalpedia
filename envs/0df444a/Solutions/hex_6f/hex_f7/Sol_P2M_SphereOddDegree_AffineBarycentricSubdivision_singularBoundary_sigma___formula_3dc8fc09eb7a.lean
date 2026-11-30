-- Prove2me | solution 1 for P2M_SphereOddDegree_AffineBarycentricSubdivision_singularBoundary_sigma___formula_3dc8fc09eb7a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:58:22.366961+00:00
-- url     : https://prove2.me/submissions/2e2c144c-acf9-43ba-af36-25ca9ab04326

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X (n + 1)) :
    Sigma.ι (fun (_ : singularSimplices X (n + 1)) => ModuleCat.of R R) σ
        ≫ singularBoundary R X n
      = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R)
            (AlexanderWhitney.faceSimplex X n i σ) :=
  @SSet.ιChainComplex_d (ModuleCat R) _ _ _ (TopCat.toSSet.obj X) (ModuleCat.of R R) n σ
end SphereOddDegree.AffineBarycentricSubdivision
