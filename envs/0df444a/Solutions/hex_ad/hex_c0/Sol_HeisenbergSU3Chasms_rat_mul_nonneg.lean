-- Prove2me | solution 1 for HeisenbergSU3Chasms.rat_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:00:00.213288+00:00
-- url     : https://prove2.me/submissions/f4a1eddd-6ec6-4e53-a0c0-1494cc29e3ac

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb
