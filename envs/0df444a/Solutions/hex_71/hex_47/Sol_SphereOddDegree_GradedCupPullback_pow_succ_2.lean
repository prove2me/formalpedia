-- Prove2me | solution 2 for SphereOddDegree.GradedCupPullback.pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:45.949121+00:00
-- url     : https://prove2.me/submissions/3d5a359d-f225-4e9d-aacb-7550ce7b0f88

import Mathlib
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.GradedCupPullback
variable {A : ℕ → Type*}
theorem solution (G : GradedCupPullback A) (x : A 1) (n : ℕ) :
    G.pow x (n + 1) = G.cup (G.pow x n) x := by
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
  | (try unfold G.pow; try unfold G.cup; first | rfl | omega | ring | norm_num | simp_all | grind)
