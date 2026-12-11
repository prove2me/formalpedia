-- Prove2me | solution 2 for HeisenbergSU3Chasms.rat_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:00:40.457741+00:00
-- url     : https://prove2.me/submissions/5de3352d-7870-4d8d-b612-1aadaa441d67

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Rat.mul_nonneg ha hb
