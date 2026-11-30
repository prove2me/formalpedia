-- Prove2me | solution 1 for FactorialHypergraph.sum_cChi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:54.217145+00:00
-- url     : https://prove2.me/submissions/18a9df42-f99a-4332-84ea-07ece2f987ba

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_6e.hex_f4.Thm_FactorialHypergraph_filter_prime_Ioc

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution (n : ℕ) : ∑ k ∈ Finset.Ioc 1 n, cChi k = primeChiLogSum n := by
  classical
  rw [primeChiLogSum, ← filter_prime_Ioc n, Finset.sum_filter]
  rfl
end FactorialHypergraph
