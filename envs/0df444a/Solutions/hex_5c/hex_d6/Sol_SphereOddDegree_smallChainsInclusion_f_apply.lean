-- Prove2me | solution 1 for SphereOddDegree.smallChainsInclusion_f_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:22:37.23319+00:00
-- url     : https://prove2.me/submissions/e366dbeb-79a2-4408-b5c9-c41d4b330a28

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution
    {𝒰 : OpenCoverData X} (n : ℕ) (c : smallChainSubmodule R X 𝒰 n) :
    ((smallChainsInclusion R X 𝒰).f n).hom c = (c : singularChainGroup R X n) :=
  rfl
end SphereOddDegree
