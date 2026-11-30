-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyLinearMap_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:05:54.232128+00:00
-- url     : https://prove2.me/submissions/91bdf870-85d7-4c96-bc69-782f17055934

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) (c : singularChainGroup R X n) :
    barycentricSubdivisionIterHomotopyLinearMap R X (N+1) n c
      = barycentricSubdivisionIterHomotopyLinearMap R X N n c
        + barycentricSubdivisionIterLinearMap R X N (n+1)
            ((barycentricSubdivisionHomotopyLinearMap R X n).hom c) := rfl
end SphereOddDegree.AffineBarycentricSubdivision
