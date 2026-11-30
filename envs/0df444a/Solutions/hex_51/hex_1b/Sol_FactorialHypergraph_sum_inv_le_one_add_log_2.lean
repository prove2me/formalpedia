-- Prove2me | solution 2 for FactorialHypergraph.sum_inv_le_one_add_log
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T16:10:36.559748+00:00
-- url     : https://prove2.me/submissions/5e39276d-4224-4eac-9697-c890f959029e

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  have e : (harmonic N : ℝ) = ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [← e]; exact h

