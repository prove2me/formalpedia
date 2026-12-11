-- Prove2me | solution 1 for ModPHammingCapacity.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:17:03.534146+00:00
-- url     : https://prove2.me/submissions/00c6ff2a-b6d4-4b29-811d-26e4efdd8a80

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (x : Int) : 0 ≤ x * x := by nlinarith [sq_nonneg x]
