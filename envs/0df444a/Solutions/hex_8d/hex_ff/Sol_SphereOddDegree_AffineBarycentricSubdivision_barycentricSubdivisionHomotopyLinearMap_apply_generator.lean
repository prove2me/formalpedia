-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionHomotopyLinearMap_apply_generator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:31:06.635516+00:00
-- url     : https://prove2.me/submissions/295c0a53-0fb7-44b5-8293-fc823e6aa346

import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Mathlib
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Theorems.hex_91.hex_f6.Thm_SphereOddDegree_AffineBarycentricSubdivision_homotopyFromUniversal_generator

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    (barycentricSubdivisionHomotopyLinearMap R X n).hom (chainGenerator R X n σ)
      = (singularChainMap R (TopCat.ofHom (singularSimplexAsContinuousMap X n σ)) (n + 1)).hom
          (barycentricHomotopyUniversal R n) := by
  rw [barycentricSubdivisionHomotopyLinearMap, homotopyFromUniversal_generator]
end SphereOddDegree.AffineBarycentricSubdivision
