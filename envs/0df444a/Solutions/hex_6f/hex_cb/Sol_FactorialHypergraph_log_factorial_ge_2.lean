-- Prove2me | solution 2 for FactorialHypergraph.log_factorial_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:04:43.818302+00:00
-- url     : https://prove2.me/submissions/b647221d-4095-42c7-996a-9d3c516bd072

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Theorems.hex_87.hex_0c.Thm_FactorialHypergraph_pow_div_exp_le_factorial

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (n : ℕ) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := pow_div_exp_le_factorial n
  have hpos : (0 : ℝ) < ((n : ℝ) ^ n) / Real.exp n := by positivity
  have := Real.log_le_log hpos h
  calc (n : ℝ) * Real.log n - n
      = Real.log (((n : ℝ) ^ n) / Real.exp n) := by
        rw [Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp]
    _ ≤ Real.log (n.factorial : ℝ) := this
end FactorialHypergraph
