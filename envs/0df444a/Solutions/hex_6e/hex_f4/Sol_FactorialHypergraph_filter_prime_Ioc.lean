-- Prove2me | solution 1 for FactorialHypergraph.filter_prime_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:11:06.145699+00:00
-- url     : https://prove2.me/submissions/e56fb8f0-0acb-43ac-a46a-5bc7ad0d46db

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE


set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution (n : ℕ) : (Finset.Ioc 1 n).filter Nat.Prime = primesLE n := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, mem_primesLE]
  constructor
  · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨h2, hp⟩
  · rintro ⟨h1, hp⟩; exact ⟨⟨hp.one_lt, h1⟩, hp⟩
end FactorialHypergraph
