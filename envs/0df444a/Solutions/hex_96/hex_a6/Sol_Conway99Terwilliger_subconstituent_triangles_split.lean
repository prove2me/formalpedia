-- Prove2me | solution 1 for Conway99Terwilliger.subconstituent_triangles_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:19:12.234952+00:00
-- url     : https://prove2.me/submissions/b8cd5481-4300-4ca8-a7c1-f905a10dbf48

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    84 * 14 / 6 + 7 = 203 ∧ (231 - 7 - 84 : Nat) = 140 ∧ 840 / 6 = 140 := by decide
