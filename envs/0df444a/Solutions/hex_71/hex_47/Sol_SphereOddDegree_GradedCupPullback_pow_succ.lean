-- Prove2me | solution 1 for SphereOddDegree.GradedCupPullback.pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:16.886738+00:00
-- url     : https://prove2.me/submissions/302d43b7-b01a-4434-b5d3-b518415ea37c

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.GradedCupPullback
variable {A : ℕ → Type*}
namespace SphereOddDegree.GradedCupPullback
theorem _root_.solution (G : GradedCupPullback A) (x : A 1) (n : ℕ) :
    G.pow x (n + 1) = G.cup (G.pow x n) x := rfl
end SphereOddDegree.GradedCupPullback
