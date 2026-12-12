-- Prove2me | solution 1 for TreeCoverHarmonicSharp.optimal_constant_and_compression
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:11:09.462576+00:00
-- url     : https://prove2.me/submissions/52cd3a00-71e4-4994-892c-064abfc40193

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution :
    1131 * 1131 < 128 * 10000 ∧
    128 * 10000 < 1132 * 1132 ∧
    2 * (1544 * 1544) < 2184 * 2184 := by
  decide
