-- Prove2me | solution 1 for ExteriorOperatorJensen.gurvits_gk_strict_decrease
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:06:42.557781+00:00
-- url     : https://prove2.me/submissions/29e4051f-7a77-4656-a461-2b8ba9417c99

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen
theorem solution :
    1 * 9 > 4 * 2 ∧ 4 * 64 > 27 * 9 ∧ 27 * 625 > 256 * 64 := by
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
