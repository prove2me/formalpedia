-- Prove2me | solution 2 for SphereOddDegree.cochainCast_eval_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:27:46.354176+00:00
-- url     : https://prove2.me/submissions/353c3fdb-9491-4872-8bda-7ddbb3f91933

import Mathlib
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Theorems.hex_ce.hex_06.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_right_succ

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
theorem solution (R : Type) [CommRing R] (X : TopCat.{0}) (p q : ℕ)
    (χ : singularCochainGroup R X (p + (q + 1))) (σ : singularSimplices X (p + q + 1)) :
    cochainEval (p + q + 1) (cochainCast (aw_degree_right_succ p q) χ) σ
      = cochainEval (p + (q + 1)) χ σ := by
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
  | (try unfold cochainEval; try unfold cochainCast; try unfold aw_degree_right_succ; first | rfl | omega | ring | norm_num | simp_all | grind)
