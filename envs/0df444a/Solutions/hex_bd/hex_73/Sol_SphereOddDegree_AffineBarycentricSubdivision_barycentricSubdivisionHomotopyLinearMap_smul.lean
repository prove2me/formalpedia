-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionHomotopyLinearMap_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:44:41.039327+00:00
-- url     : https://prove2.me/submissions/9cbfc6a0-a3c0-410b-9397-425f811063ae

import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Mathlib
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (a : R) (c : singularChainGroup R X n) :
    (barycentricSubdivisionHomotopyLinearMap R X n).hom (a • c)
      = a • (barycentricSubdivisionHomotopyLinearMap R X n).hom c :=
  map_smul _ a c
end SphereOddDegree.AffineBarycentricSubdivision
