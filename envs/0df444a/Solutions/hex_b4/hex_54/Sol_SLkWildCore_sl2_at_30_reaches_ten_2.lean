-- Prove2me | solution 2 for SLkWildCore.sl2_at_30_reaches_ten
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:23:47.783756+00:00
-- url     : https://prove2.me/submissions/5f7e117e-31b4-4c58-8b4c-970d98226d3a

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution : weightedWildScore10 30 = 12 := by decide
