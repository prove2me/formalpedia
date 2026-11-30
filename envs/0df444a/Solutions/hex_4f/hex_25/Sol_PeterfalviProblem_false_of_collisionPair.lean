-- Prove2me | solution 1 for PeterfalviProblem.false_of_collisionPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:17:37.576247+00:00
-- url     : https://prove2.me/submissions/2ad9dc88-65a3-4b13-973a-ed8da96da090

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Theorems.hex_19.hex_a1.Thm_PeterfalviProblem_CollisionPair_frobenius_iterate
import Theorems.hex_6c.hex_fe.Thm_PeterfalviProblem_ConjPair_of_collisionPair
import Theorems.hex_82.hex_2e.Thm_PeterfalviProblem_CollisionPair_left_ne_zero
import Theorems.hex_29.hex_35.Thm_PeterfalviProblem_false_of_conjPair_frobenius_family

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open Polynomial
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {S S' : GaloisField p q} (hpair : CollisionPair p q e S S') : False :=
  false_of_conjPair_frobenius_family data hp hqprime hq3 hqodd he hcube hexp
    (CollisionPair.left_ne_zero hcube hpair)
    (fun j => ConjPair.of_collisionPair data hp hqprime.ne_zero hexp
      (hpair.frobenius_iterate j))
end PeterfalviProblem
