-- Prove2me | solution 2 for HeisenbergSU3Chasms.heisenberg_prime_spectrum_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:06:20.22884+00:00
-- url     : https://prove2.me/submissions/51a2b126-fc3f-4d66-99e0-dc75f41504ff

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (p : Rat) :
    1 + p * (p - 1) + 2 * (p - 1) + p * (p - 1) + (p - 1) * (p * p - p - 1) = p * p * p := by
  grind
