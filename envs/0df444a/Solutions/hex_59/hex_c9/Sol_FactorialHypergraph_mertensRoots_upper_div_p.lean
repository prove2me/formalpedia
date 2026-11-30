-- Prove2me | solution 1 for FactorialHypergraph.mertensRoots_upper_div_p
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:31:46.070995+00:00
-- url     : https://prove2.me/submissions/632c195d-e6eb-4086-9542-2ad017aeaa1a

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE
import Theorems.hex_72.hex_30.Thm_FactorialHypergraph_mertensRoots_unconditional


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ p ∈ primesLE N, (rootCount p : ℝ) * Real.log p / p ≤ Real.log N + C := by
  obtain ⟨C, hC0, hC⟩ := mertensRoots_unconditional
  refine ⟨C, hC0, fun N hN => ?_⟩
  refine le_trans (Finset.sum_le_sum fun p hp => ?_) (hC N hN)
  have hpp := (mem_primesLE.mp hp).2
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
  have hnum : 0 ≤ (rootCount p : ℝ) * Real.log p :=
    mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
  gcongr <;> linarith
end FactorialHypergraph
