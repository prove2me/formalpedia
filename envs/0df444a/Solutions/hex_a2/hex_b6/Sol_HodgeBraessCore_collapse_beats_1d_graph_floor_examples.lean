-- Prove2me | solution 1 for HodgeBraessCore.collapse_beats_1d_graph_floor_examples
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:59:35.946605+00:00
-- url     : https://prove2.me/submissions/d80eba48-3389-43d9-a69e-910e42673b5c

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore

theorem solution :
    9 * (9 * 7 + 3) * (9 * 7 + 3) < 4 ^ 8 - 1 ∧
    9 * (9 * 8 + 3) * (9 * 8 + 3) < 4 ^ 9 - 1 ∧
    9 * (9 * 9 + 3) * (9 * 9 + 3) < 4 ^ 10 - 1 := by
  decide
