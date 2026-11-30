-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineSubdivContinuousMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:37:20.37572+00:00
-- url     : https://prove2.me/submissions/fbbec0ee-c6c8-4664-ace5-be083cb5c173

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
theorem _root_.solution (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (x : Delta n) :
    affineSubdivContinuousMap n π x = affineSubdivMap n π x := rfl
end SphereOddDegree.AffineBarycentricSubdivision
