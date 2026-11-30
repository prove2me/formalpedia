-- Prove2me | solution 1 for FactorialHypergraph.sum_cPrime_invLog
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:08:55.746155+00:00
-- url     : https://prove2.me/submissions/8beafbdb-4896-42ce-889c-e8f3760c6552

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_6e.hex_f4.Thm_FactorialHypergraph_filter_prime_Ioc
import Theorems.hex_8c.hex_36.Thm_FactorialHypergraph_log_pos_of_two_le

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    ∑ n ∈ Finset.Ioc 1 N, cPrime n * invLog n = ∑ p ∈ primesLE N, (1 : ℝ) / p := by
  classical
  rw [← filter_prime_Ioc N, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.mem_Ioc] at hn
  by_cases hp : n.Prime
  · have hn2 : 2 ≤ n := hp.two_le
    have hlog : Real.log n ≠ 0 := (log_pos_of_two_le hn2).ne'
    have hn0 : (n : ℝ) ≠ 0 := by
      have : 0 < n := by omega
      positivity
    simp only [cPrime, invLog, hp, if_true]
    field_simp
  · simp [cPrime, hp]
end FactorialHypergraph
