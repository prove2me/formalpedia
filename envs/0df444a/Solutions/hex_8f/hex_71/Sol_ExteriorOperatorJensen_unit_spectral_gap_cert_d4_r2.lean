-- Prove2me | solution 1 for ExteriorOperatorJensen.unit_spectral_gap_cert_d4_r2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:06:55.864296+00:00
-- url     : https://prove2.me/submissions/d9c2dd4f-aa08-401e-945b-f3e9f89c7969

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen
theorem solution :
    160 * 42 + 160 * 5 = 47 * 160 ∧ 47 > 42 := by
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
