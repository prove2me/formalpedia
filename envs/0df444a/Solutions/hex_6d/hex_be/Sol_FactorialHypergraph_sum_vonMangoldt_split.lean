-- Prove2me | solution 1 for FactorialHypergraph.sum_vonMangoldt_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:48:17.248132+00:00
-- url     : https://prove2.me/submissions/db2abb60-0c24-4177-b116-67b70ee6292e

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Theorems.hex_e4.hex_11.Thm_FactorialHypergraph_filter_prime_Icc_eq
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / n
      = (∑ p ∈ primesLE N, Real.log p / p)
        + ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
            ArithmeticFunction.vonMangoldt n / n := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => Nat.Prime n)]
  congr 1
  rw [filter_prime_Icc_eq N]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_primesLE.mp hp).2]
end FactorialHypergraph
