-- Prove2me | solution 1 for BornRigidity.d3_strict_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:36:05.322973+00:00
-- url     : https://prove2.me/submissions/a12ed0af-5dd5-4e27-8e3a-80e9028329ec

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution :
    3 * 45 < 77 * 2 ∧ 77 * 5 < 9 * 45 := by
  omega
