-- Prove2me | solution 2 for Miyadera2026.small_ties
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T16:53:19.71002+00:00
-- url     : https://prove2.me/submissions/5f9c30b7-1ea5-4764-b8a4-b2f7019d3da6

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs

set_option autoImplicit false

open Miyadera2026

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem solution :
    W 4 1 = 0 ∧ W 4 2 = 0 ∧ W 6 2 = 0 ∧ W 6 3 = 0 ∧
      D 4 1 = 0 ∧ D 4 2 = 0 ∧ D 6 2 = 0 ∧ D 6 3 = 0 := by
  decide
