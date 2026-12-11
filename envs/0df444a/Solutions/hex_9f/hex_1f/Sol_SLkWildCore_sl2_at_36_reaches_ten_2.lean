-- Prove2me | solution 2 for SLkWildCore.sl2_at_36_reaches_ten
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:23:59.132526+00:00
-- url     : https://prove2.me/submissions/afe9c4c4-a370-4dec-922f-bfa8d4f4e26a

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution : weightedWildScore10 36 = 10 := by decide
