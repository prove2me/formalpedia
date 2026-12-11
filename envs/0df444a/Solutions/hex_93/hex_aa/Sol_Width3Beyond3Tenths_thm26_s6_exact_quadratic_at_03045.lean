-- Prove2me | solution 1 for Width3Beyond3Tenths.thm26_s6_exact_quadratic_at_03045
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:26:48.584136+00:00
-- url     : https://prove2.me/submissions/0100fb5d-6f57-42cb-bdc3-fbdcc48ac60e

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution :
    let d : Int := 3045; let S : Int := 10000
    2 * S * S - 5 * d * S - 5 * d * d > 0 := by decide
