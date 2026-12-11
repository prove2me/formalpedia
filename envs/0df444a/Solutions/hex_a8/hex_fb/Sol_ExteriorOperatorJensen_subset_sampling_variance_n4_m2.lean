-- Prove2me | solution 1 for ExteriorOperatorJensen.subset_sampling_variance_n4_m2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:06:45.762802+00:00
-- url     : https://prove2.me/submissions/f0724cb8-6547-4896-b75d-7447e4acbaf4

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen
theorem solution (a1 a2 a3 a4 S : Int) (h : a1 + a2 + a3 + a4 = S) :
    4 * ((2 * (a1 + a2) - S) * (2 * (a1 + a2) - S)
       + (2 * (a1 + a3) - S) * (2 * (a1 + a3) - S)
       + (2 * (a1 + a4) - S) * (2 * (a1 + a4) - S)
       + (2 * (a2 + a3) - S) * (2 * (a2 + a3) - S)
       + (2 * (a2 + a4) - S) * (2 * (a2 + a4) - S)
       + (2 * (a3 + a4) - S) * (2 * (a3 + a4) - S))
    = 2 * ((4 * a1 - S) * (4 * a1 - S)
         + (4 * a2 - S) * (4 * a2 - S)
         + (4 * a3 - S) * (4 * a3 - S)
         + (4 * a4 - S) * (4 * a4 - S)) := by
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
