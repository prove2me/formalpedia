-- Prove2me | solution 1 for HeisenbergSU3Chasms.heisenberg_prime_spectrum_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:03:16.099466+00:00
-- url     : https://prove2.me/submissions/70867072-768b-4c4c-be5d-ad1af0c00ef5

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms
theorem solution (p : Rat) :
    1 + p * (p - 1) + 2 * (p - 1) + p * (p - 1) + (p - 1) * (p * p - p - 1) = p * p * p := by
  first
    | (intros; grind)
    | grind
    | (intros; simp only []; grind)
    | (intro p q disc lam; subst_vars; grind)
    | (simp only []; decide)
