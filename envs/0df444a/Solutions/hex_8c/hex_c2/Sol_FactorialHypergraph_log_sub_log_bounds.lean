-- Prove2me | solution 1 for FactorialHypergraph.log_sub_log_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:24:09.809979+00:00
-- url     : https://prove2.me/submissions/48b71e6d-a814-474a-8d87-f60f41dd6716

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ (b - a) / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  constructor
  · have h := Real.log_le_sub_one_of_pos (x := a / b) (by positivity)
    rw [Real.log_div ha.ne' hb.ne'] at h
    have hrw : a / b - 1 = -((b - a) / b) := by field_simp; ring
    rw [hrw] at h
    linarith
  · have h := Real.log_le_sub_one_of_pos (x := b / a) (by positivity)
    rw [Real.log_div hb.ne' ha.ne'] at h
    have hrw : b / a - 1 = (b - a) / a := by field_simp
    rw [hrw] at h
    linarith
end FactorialHypergraph
