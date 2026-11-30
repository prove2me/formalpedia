-- Prove2me | solution 1 for SphereOddDegree.GradedCupPullback.pull_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:17.558714+00:00
-- url     : https://prove2.me/submissions/8ad1862d-2423-408e-ac21-e79b3ddcd05e

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.GradedCupPullback
variable {A : ℕ → Type*}
namespace SphereOddDegree.GradedCupPullback
theorem _root_.solution (G : GradedCupPullback A) (x : A 1) :
    ∀ n, G.pull (G.pow x n) = G.pow (G.pull x) n
  | 0 => G.pull_one
  | (n + 1) => by rw [pow, pow, G.pull_cup, solution]
end SphereOddDegree.GradedCupPullback
