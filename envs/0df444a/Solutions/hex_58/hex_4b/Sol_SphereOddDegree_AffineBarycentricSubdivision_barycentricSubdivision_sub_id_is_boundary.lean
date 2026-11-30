-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivision_sub_id_is_boundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:08:08.83982+00:00
-- url     : https://prove2.me/submissions/48b4dbc5-69e5-4503-8de4-2f3216c67f36

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Mathlib
import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Theorems.hex_b4.hex_2e.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionHomotopy_boundary_formula


set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (c : singularChainGroup R X n) :
    (barycentricSubdivisionLinearMap R X n).hom c - c
      = -((singularBoundary R X n).hom
            ((barycentricSubdivisionHomotopyLinearMap R X n).hom c)
          + homotopyBoundaryTerm R X n c) := by
  rw [show (singularBoundary R X n).hom
        ((barycentricSubdivisionHomotopyLinearMap R X n).hom c)
        + homotopyBoundaryTerm R X n c
        = c - (barycentricSubdivisionLinearMap R X n).hom c from
      barycentricSubdivisionHomotopy_boundary_formula R X n c]
  abel
end SphereOddDegree.AffineBarycentricSubdivision
