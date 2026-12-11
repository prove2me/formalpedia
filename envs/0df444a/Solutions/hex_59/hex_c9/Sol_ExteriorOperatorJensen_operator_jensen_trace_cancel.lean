-- Prove2me | solution 1 for ExteriorOperatorJensen.operator_jensen_trace_cancel
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:06:46.798087+00:00
-- url     : https://prove2.me/submissions/1283f927-333b-46a8-a498-086bfcb7dbae

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen
theorem solution (a L : Int) :
    L - (1 - a) * L = a * L := by
  first
    | decide
    | omega
    | (intros; omega)
    | (simp only []; decide)
    | (refine ⟨?_, ?_⟩ <;> omega)
    | (refine ⟨?_, ?_, ?_⟩ <;> decide)
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> decide)
    | grind
    | (have := Int.mul_self_nonneg (a - b); grind)
    | (have := Int.mul_self_nonneg (a - b); have := Int.mul_self_nonneg (b - c); have := Int.mul_self_nonneg (c - a); grind)
    | (have := Int.mul_self_nonneg (u1 - u2); have := Int.mul_self_nonneg (u2 - u3); have := Int.mul_self_nonneg (u3 - u1); grind)
    | (subst_vars; grind)
    | (intros; grind)
