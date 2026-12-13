-- Prove2me | solution 2 for SphereOddDegree.cochainEval_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:18.055345+00:00
-- url     : https://prove2.me/submissions/abbc720f-1ad1-4a7c-8a2c-081acaa4864f

import Mathlib
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree
theorem solution {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (τ : singularSimplices Z p) :
    cochainEval p (0 : singularCochainGroup R Z p) τ = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold singularCochainGroup; first | rfl | simp_all | ring | omega | grind | aesop)
