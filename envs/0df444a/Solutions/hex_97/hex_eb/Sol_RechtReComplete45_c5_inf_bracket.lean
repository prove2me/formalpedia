-- Prove2me | solution 1 for RechtReComplete45.c5_inf_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:57:03.887464+00:00
-- url     : https://prove2.me/submissions/41af008c-596e-4c7b-9209-c6615ab93679

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
open RechtReComplete45

theorem solution : ((1024 : Int) * (1 * 1) - 352 * (1 * 3) - (3 * 3) < 0) ∧     ((1024 : Int) * (7 * 7) - 352 * (7 * 20) - (20 * 20) > 0) := by decide
