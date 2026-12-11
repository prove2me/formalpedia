-- Prove2me | solution 1 for ExteriorOperatorJensen.q3_derangement_equality_witness
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:06:49.851584+00:00
-- url     : https://prove2.me/submissions/0167baba-7c53-45fc-a951-69af9f2d9097

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen
theorem solution :
    (-2 : Int) + 1 + 1 = 0 ∧
    2 * ((-2) * (-2) + 1 * 1 + 1 * 1) + 2 * ((-2) * (-2) * (-2) + 1 * 1 * 1 + 1 * 1 * 1) = 0 := by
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
