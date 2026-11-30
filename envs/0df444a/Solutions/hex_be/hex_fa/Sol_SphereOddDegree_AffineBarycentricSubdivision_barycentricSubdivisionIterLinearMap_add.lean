-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterLinearMap_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:56.77703+00:00
-- url     : https://prove2.me/submissions/8f156ca6-ae38-491e-947b-cfdca1f0e29c

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Theorems.hex_18.hex_b9.Thm_P2M_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_succ__3fdaa1fd944a
import Theorems.hex_93.hex_c7.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_zero


set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R] (a b n : ℕ)
    (c : singularChainGroup R X n) :
    barycentricSubdivisionIterLinearMap R X (a + b) n c
      = barycentricSubdivisionIterLinearMap R X a n
          (barycentricSubdivisionIterLinearMap R X b n c) := by
  induction a generalizing c with
  | zero =>
    rw [zero_add, barycentricSubdivisionIterLinearMap_zero]
  | succ a ih =>
    rw [Nat.succ_add, barycentricSubdivisionIterLinearMap_succ',
        barycentricSubdivisionIterLinearMap_succ', ih]
end SphereOddDegree.AffineBarycentricSubdivision
