-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t04_syl4_binom
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:55:53.607163+00:00
-- url     : https://prove2.me/submissions/40ea3f19-a2b0-41c4-ae6a-edd413ba8e8a

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution :
    binom 2 0 + binom 2 1 + binom 2 2 = 4 := by decide
