-- Prove2me | solution 1 for FactorialHypergraph.factorial_add_two_sub_factorial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:01:58.604115+00:00
-- url     : https://prove2.me/submissions/70368260-1537-4c46-b8c6-d246907f700e

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (i : ℕ) :
    (i + 2).factorial - i.factorial = i.factorial * fq i := by
  have h : (i + 2).factorial = i.factorial * (i ^ 2 + 3 * i + 2) := by
    simp [Nat.factorial_succ]; ring
  rw [h, fq]
  have : i.factorial * (i ^ 2 + 3 * i + 2) = i.factorial * (i ^ 2 + 3 * i + 1) + i.factorial := by
    ring
  omega
end FactorialHypergraph
