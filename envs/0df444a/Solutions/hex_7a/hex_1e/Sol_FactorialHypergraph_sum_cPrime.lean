-- Prove2me | solution 1 for FactorialHypergraph.sum_cPrime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:51.403573+00:00
-- url     : https://prove2.me/submissions/8d8e6f72-4608-4aa4-8888-770be7b6e8d7

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_6e.hex_f4.Thm_FactorialHypergraph_filter_prime_Ioc

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution (n : ℕ) : ∑ k ∈ Finset.Ioc 1 n, cPrime k = primeLogSum n := by
  classical
  rw [primeLogSum, ← filter_prime_Ioc n, Finset.sum_filter]
  rfl
end FactorialHypergraph
