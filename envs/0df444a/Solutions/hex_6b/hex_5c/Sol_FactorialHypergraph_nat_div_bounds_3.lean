-- Prove2me | solution 3 for FactorialHypergraph.nat_div_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:02:47.75435+00:00
-- url     : https://prove2.me/submissions/60465295-67df-4bf7-ad12-ba48cea01f95

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution (x m : ℕ) (hm : 0 < m) :
    ((x / m : ℕ) : ℝ) ≤ (x : ℝ) / (m : ℝ) ∧ (x : ℝ) / (m : ℝ) < ((x / m : ℕ) : ℝ) + 1 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  constructor
  · exact Nat.cast_div_le
  · rw [div_lt_iff₀ hm']
    have h := Nat.lt_div_mul_add (a := x) hm
    have h' : (x : ℝ) < ((x / m : ℕ) : ℝ) * m + m := by exact_mod_cast h
    linarith

