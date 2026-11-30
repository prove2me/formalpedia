-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.homotopyBoundaryTerm_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:46:12.670613+00:00
-- url     : https://prove2.me/submissions/48201b9e-4579-41be-a6db-313160620c61

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R] (X : TopCat.{0})
    (c : singularChainGroup R X 0) :
    homotopyBoundaryTerm R X 0 c = 0 := rfl
end SphereOddDegree.AffineBarycentricSubdivision
