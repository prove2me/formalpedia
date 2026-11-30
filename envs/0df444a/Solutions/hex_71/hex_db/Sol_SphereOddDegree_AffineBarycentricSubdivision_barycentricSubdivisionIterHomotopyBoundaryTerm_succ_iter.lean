-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyBoundaryTerm_succ_iter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:38.392507+00:00
-- url     : https://prove2.me/submissions/cfd798cd-8733-444b-b091-d7b311bf28ac

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Theorems.hex_6a.hex_43.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyLinearMap_succ
import Theorems.hex_7b.hex_9f.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyBoundaryTerm_zero
import Theorems.hex_2b.hex_73.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyBoundaryTerm_succ
import Theorems.hex_cc.hex_eb.Thm_SphereOddDegree_AffineBarycentricSubdivision_homotopyBoundaryTerm_succ
import Theorems.hex_76.hex_b4.Thm_SphereOddDegree_AffineBarycentricSubdivision_homotopyBoundaryTerm_zero


set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) (c : singularChainGroup R X n) :
    barycentricSubdivisionIterHomotopyBoundaryTerm R X (N+1) n c
      = barycentricSubdivisionIterHomotopyBoundaryTerm R X N n c
        + barycentricSubdivisionIterLinearMap R X N n (homotopyBoundaryTerm R X n c) := by
  cases n with
  | zero =>
    rw [barycentricSubdivisionIterHomotopyBoundaryTerm_zero,
        barycentricSubdivisionIterHomotopyBoundaryTerm_zero,
        homotopyBoundaryTerm_zero, map_zero, add_zero]
  | succ m =>
    rw [barycentricSubdivisionIterHomotopyBoundaryTerm_succ,
        barycentricSubdivisionIterHomotopyLinearMap_succ,
        homotopyBoundaryTerm_succ,
        barycentricSubdivisionIterHomotopyBoundaryTerm_succ]
end SphereOddDegree.AffineBarycentricSubdivision
