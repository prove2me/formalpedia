-- Prove2me | solution 1 for ExteriorOperatorJensen.frobenius_trace_sq_identity_3
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:06:47.801579+00:00
-- url     : https://prove2.me/submissions/21aeaf92-5b63-4741-b3f7-5e0c4d1e17a6

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen
theorem solution (p1 p2 p3 S : Int) (h : p1 + p2 + p3 = S) :
    3 * (3 * (p1 * p1 + p2 * p2 + p3 * p3) - S * S)
    = (3 * p1 - S) * (3 * p1 - S) + (3 * p2 - S) * (3 * p2 - S) + (3 * p3 - S) * (3 * p3 - S) := by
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
