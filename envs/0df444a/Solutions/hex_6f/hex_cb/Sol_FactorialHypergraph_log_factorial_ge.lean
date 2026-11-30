-- Prove2me | solution 1 for FactorialHypergraph.log_factorial_ge
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T17:40:33.285792+00:00
-- url     : https://prove2.me/submissions/4fa673d5-4110-4771-b886-0efc06cffaef

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution (n : ℕ) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hf : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := Real.pow_div_factorial_le_exp _ hn'.le n
  rw [div_le_iff₀ hf] at h
  have h2 : Real.log ((n:ℝ) ^ n) ≤ Real.log (Real.exp n * n.factorial) :=
    Real.log_le_log (pow_pos hn' n) h
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at h2
  linarith
