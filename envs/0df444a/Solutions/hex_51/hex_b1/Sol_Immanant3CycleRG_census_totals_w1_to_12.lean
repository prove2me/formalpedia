-- Prove2me | solution 1 for Immanant3CycleRG.census_totals_w1_to_12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:01:03.724664+00:00
-- url     : https://prove2.me/submissions/029b0493-1474-4567-afab-26565fb70a04

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution :
    1 + 2 + 3 + 5 + 7 + 11 + 15 + 22 + 30 + 42 + 56 + 77 = 271 ∧
    1 + 1 + 2 + 1 + 2 + 2 + 2 + 2 + 2 + 3 + 2 + 3 = 23 := by
  constructor <;> omega
