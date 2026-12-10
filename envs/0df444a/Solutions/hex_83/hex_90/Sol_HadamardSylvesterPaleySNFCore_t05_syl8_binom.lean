-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t05_syl8_binom
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:56:10.318386+00:00
-- url     : https://prove2.me/submissions/1bf2876c-7510-41f7-b658-72854a301783

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution :
    binom 3 0 + binom 3 1 + binom 3 2 + binom 3 3 = 8 := by decide
