-- Prove2me | solution 2 for FactorialHypergraph.log_sub_log_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:02:49.035332+00:00
-- url     : https://prove2.me/submissions/822b084a-5fdb-4fb4-bafc-a5ebf3e2b9a0

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem solution {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ (b - a) / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h
    have : a / b - 1 = -((b - a) / b) := by field_simp; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    have : b / a - 1 = (b - a) / a := by field_simp
    linarith

