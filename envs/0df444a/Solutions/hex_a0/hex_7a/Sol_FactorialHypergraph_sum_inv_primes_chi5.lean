-- Prove2me | solution 1 for FactorialHypergraph.sum_inv_primes_chi5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:55:05.812195+00:00
-- url     : https://prove2.me/submissions/ffaa9f6c-9799-45ea-bd63-924b1567a26b

import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Theorems.hex_85.hex_43.Thm_FactorialHypergraph_sum_inv_primes_chi5_unconditional


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N →
      |(∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p)
        - Real.log (Real.log N) / 2| ≤ C :=
  sum_inv_primes_chi5_unconditional
end FactorialHypergraph
