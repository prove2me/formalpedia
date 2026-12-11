-- Prove2me | solution 2 for RechtReComplete45.c5_inf_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:30:06.187643+00:00
-- url     : https://prove2.me/submissions/692f299c-bbee-4fcb-9f32-6057ae8bd97e

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution :
    ((1024 : Int) * (1 * 1) - 352 * (1 * 3) - (3 * 3) < 0) ∧
    ((1024 : Int) * (7 * 7) - 352 * (7 * 20) - (20 * 20) > 0) := by decide
