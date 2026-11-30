-- Prove2me | solution 1 for PeterfalviProblem.conjPair_aeval_of_frobenius_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:49:52.474122+00:00
-- url     : https://prove2.me/submissions/16da27d1-f2c8-4bcb-ae84-c209d02f8dbe

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Theorems.hex_17.hex_d8.Thm_PeterfalviProblem_ConjPair_nsmul
import Theorems.hex_26.hex_ce.Thm_PeterfalviProblem_ConjPair_sum
import Theorems.hex_8a.hex_a2.Thm_PeterfalviProblem_aeval_frobEnd_apply


set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open Polynomial
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) {e : ℕ}
    {S S' : GaloisField p q}
    (hfam : ∀ j : ℕ, ConjPair data e (S ^ p ^ j) (S' ^ p ^ j)) (c : (ZMod p)[X]) :
    ConjPair data e (aeval (frobEnd p q) c S) (aeval (frobEnd p q) c S') := by
  rw [aeval_frobEnd_apply, aeval_frobEnd_apply]
  exact ConjPair.sum _ _ _ fun j _ => (hfam j).nsmul _
end PeterfalviProblem
