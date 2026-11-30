-- Prove2me | solution 2 for FactorialHypergraph.nat_div_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:36:27.160176+00:00
-- url     : https://prove2.me/submissions/c60e2c87-354c-460d-aded-725506c12417

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (x m : ℕ) (hm : 0 < m) :
    ((x / m : ℕ) : ℝ) ≤ (x : ℝ) / (m : ℝ) ∧ (x : ℝ) / (m : ℝ) < ((x / m : ℕ) : ℝ) + 1 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine ⟨Nat.cast_div_le, ?_⟩
  have h1 : m * (x / m) + x % m = x := Nat.div_add_mod x m
  have h2 : x % m < m := Nat.mod_lt _ hm
  have h1R : (m : ℝ) * ((x / m : ℕ) : ℝ) + ((x % m : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast h1
  have h2R : ((x % m : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast h2
  rw [div_lt_iff₀ hmR]
  nlinarith
end FactorialHypergraph
