-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.affineSubdivContinuousMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:41.900978+00:00
-- url     : https://prove2.me/submissions/5eba8493-ffae-4497-baa4-5183f966a2f4

import Mathlib
import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
theorem solution (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (x : Delta n) :
    affineSubdivContinuousMap n π x = affineSubdivMap n π x := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold affineSubdivContinuousMap; try unfold affineSubdivMap; first | fun_prop | continuity | measurability | simp_all | aesop)
