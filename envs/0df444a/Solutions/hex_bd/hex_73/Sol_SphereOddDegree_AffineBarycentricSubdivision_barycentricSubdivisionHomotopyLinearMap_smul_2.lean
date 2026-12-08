-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionHomotopyLinearMap_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:10:57.07162+00:00
-- url     : https://prove2.me/submissions/051e0214-743c-4ad1-90ca-cf8d13591917

import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Mathlib
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
theorem solution (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (a : R) (c : singularChainGroup R X n) :
    (barycentricSubdivisionHomotopyLinearMap R X n).hom (a • c)
      = a • (barycentricSubdivisionHomotopyLinearMap R X n).hom c := by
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
  | (try unfold barycentricSubdivisionHomotopyLinearMap; first | rfl | omega | ring | norm_num | simp_all | grind)
