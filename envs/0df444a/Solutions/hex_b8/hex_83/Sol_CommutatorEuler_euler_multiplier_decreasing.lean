-- Prove2me | solution 1 for CommutatorEuler.euler_multiplier_decreasing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:13:23.416618+00:00
-- url     : https://prove2.me/submissions/71b7854b-a6d4-442b-b856-edff48d72410

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (d j : Nat) (h : 2 * (j + 1) ≤ d) :
    d + 2 - (j + 1) < d + 2 - j := by
  omega
