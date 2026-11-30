-- Prove2me | solution 1 for FactorialHypergraph.nat_div_bounds
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T17:40:40.504387+00:00
-- url     : https://prove2.me/submissions/813325d9-c3f4-49b1-bdc5-94b90f7c86b8

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution (x m : ℕ) (hm : 0 < m) :
    ((x / m : ℕ) : ℝ) ≤ (x : ℝ) / (m : ℝ) ∧ (x : ℝ) / (m : ℝ) < ((x / m : ℕ) : ℝ) + 1 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨Nat.cast_div_le, ?_⟩
  rw [div_lt_iff₀ hm']
  have h1 : x < (x / m + 1) * m := by
    have := Nat.lt_div_mul_add hm (a := x)
    nlinarith [Nat.div_add_mod x m, Nat.mod_lt x hm]
  have h2 : ((x:ℕ):ℝ) < (((x / m + 1) * m : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2; linarith
