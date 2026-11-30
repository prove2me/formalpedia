-- Prove2me | solution 1 for FactorialHypergraph.mertensRoots_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:38:43.823215+00:00
-- url     : https://prove2.me/submissions/5d8d1210-6c32-4926-81e7-2ba17486c64b

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Theorems.hex_21.hex_92.Thm_FactorialHypergraph_sum_log_div_prime_ge
import Theorems.hex_cf.hex_27.Thm_FactorialHypergraph_chi5_prime_sum_bounded
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE
import Theorems.hex_ea.hex_09.Thm_FactorialHypergraph_rootCount_eq_one_add_chi5


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      Real.log N - C ≤ ∑ p ∈ primesLE N, (rootCount p : ℝ) * Real.log p / p := by
  classical
  obtain ⟨C₄, hC₄0, hC₄⟩ := sum_log_div_prime_ge
  obtain ⟨C₅, hC₅0, hC₅⟩ := chi5_prime_sum_bounded
  refine ⟨C₄ + C₅, by linarith, fun N hN => ?_⟩
  have hsplit : ∑ p ∈ primesLE N, (rootCount p : ℝ) * Real.log p / p
      = (∑ p ∈ primesLE N, Real.log p / p) + ∑ p ∈ primesLE N, chi5 p * Real.log p / p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (mem_primesLE.mp hp).2
    rw [rootCount_eq_one_add_chi5 hpp]
    ring
  have h1 := hC₄ N hN
  have h2 := neg_abs_le (∑ p ∈ primesLE N, chi5 p * Real.log p / p)
  have h3 := hC₅ N
  rw [hsplit]
  linarith
end FactorialHypergraph
