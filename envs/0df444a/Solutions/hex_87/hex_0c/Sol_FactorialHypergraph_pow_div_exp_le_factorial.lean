-- Prove2me | solution 1 for FactorialHypergraph.pow_div_exp_le_factorial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:22.800642+00:00
-- url     : https://prove2.me/submissions/4c179809-f348-447c-9073-f72620b82485

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (n : ℕ) :
    ((n : ℝ) ^ n) / Real.exp n ≤ (n.factorial : ℝ) := by
  have hsum : ∑ i ∈ Finset.range (n + 1), ((n : ℝ) ^ i / (i.factorial : ℝ)) ≤ Real.exp n :=
    Real.sum_le_exp_of_nonneg (by positivity) (n + 1)
  have hterm : ((n : ℝ) ^ n / (n.factorial : ℝ))
      ≤ ∑ i ∈ Finset.range (n + 1), ((n : ℝ) ^ i / (i.factorial : ℝ)) := by
    refine Finset.single_le_sum (f := fun i => ((n : ℝ) ^ i / (i.factorial : ℝ))) ?_ ?_
    · intro i _
      positivity
    · simp
  have h : ((n : ℝ) ^ n / (n.factorial : ℝ)) ≤ Real.exp n := le_trans hterm hsum
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by
    exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ hfac] at h
  linarith [h]
end FactorialHypergraph
