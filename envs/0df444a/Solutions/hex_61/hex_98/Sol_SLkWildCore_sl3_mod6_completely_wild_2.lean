-- Prove2me | solution 2 for SLkWildCore.sl3_mod6_completely_wild
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:25:12.226074+00:00
-- url     : https://prove2.me/submissions/5bca97e3-3ed5-4372-99c8-bac99ffae1f4

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution : checkSL3Mod6 = true := by decide
