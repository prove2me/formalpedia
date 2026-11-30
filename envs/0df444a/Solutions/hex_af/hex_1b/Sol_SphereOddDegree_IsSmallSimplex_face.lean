-- Prove2me | solution 1 for SphereOddDegree.IsSmallSimplex.face
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:21:22.525273+00:00
-- url     : https://prove2.me/submissions/02672787-a69c-4a52-a6cf-204d13df545c

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
import Theorems.hex_d9.hex_77.Thm_SphereOddDegree_IsSmallSimplex_comp_of_range_subset
import Theorems.hex_e3.hex_80.Thm_SphereOddDegree_AffineBarycentricSubdivision_faceSimplex_continuousMap


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
namespace SphereOddDegree
namespace IsSmallSimplex
theorem _root_.solution {X : TopCat.{0}} {𝒰 : OpenCoverData X} {n : ℕ}
    {σ : singularSimplices X (n + 1)} (hσ : IsSmallSimplex 𝒰 σ) (i : Fin (n + 2)) :
    IsSmallSimplex 𝒰 (AlexanderWhitney.faceSimplex X n i σ) :=
  hσ.comp_of_range_subset (cofaceTop n i) (faceSimplex_continuousMap X n i σ)
end IsSmallSimplex
end SphereOddDegree
