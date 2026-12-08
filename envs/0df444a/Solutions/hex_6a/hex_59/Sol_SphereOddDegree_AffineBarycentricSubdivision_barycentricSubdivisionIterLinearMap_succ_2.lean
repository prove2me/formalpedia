-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterLinearMap_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:35:35.303364+00:00
-- url     : https://prove2.me/submissions/6074c1b9-5300-4604-9e3b-baa872e92e25

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false
theorem solution
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) (c : singularChainGroup R X n) :
    barycentricSubdivisionIterLinearMap R X (N+1) n c
      = barycentricSubdivisionIterLinearMap R X N n
          ((barycentricSubdivisionLinearMap R X n).hom c) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold barycentricSubdivisionIterLinearMap; try unfold barycentricSubdivisionLinearMap; first | rfl | omega | ring | norm_num | simp_all | grind)
