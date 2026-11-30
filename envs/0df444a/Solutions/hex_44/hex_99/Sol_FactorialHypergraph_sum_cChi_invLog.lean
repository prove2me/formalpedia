-- Prove2me | solution 1 for FactorialHypergraph.sum_cChi_invLog
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:09:27.336133+00:00
-- url     : https://prove2.me/submissions/2fed3f9b-0b98-4b8f-8ed4-3dc2559ce17b

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_6e.hex_f4.Thm_FactorialHypergraph_filter_prime_Ioc
import Theorems.hex_8c.hex_36.Thm_FactorialHypergraph_log_pos_of_two_le

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    ∑ n ∈ Finset.Ioc 1 N, cChi n * invLog n = ∑ p ∈ primesLE N, chi5 p / p := by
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
    simp only [cChi, invLog, hp, if_true]
    field_simp
  · simp [cChi, hp]
end FactorialHypergraph
