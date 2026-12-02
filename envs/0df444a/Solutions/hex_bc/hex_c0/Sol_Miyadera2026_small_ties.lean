-- Prove2me | solution 1 for Miyadera2026.small_ties
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:53:10.783162+00:00
-- url     : https://prove2.me/submissions/6abf3543-690c-496f-a400-caa7d8cbe691

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Miyadera2026

theorem solution :
    W 4 1 = 0 ∧ W 4 2 = 0 ∧ W 6 2 = 0 ∧ W 6 3 = 0 ∧
    D 4 1 = 0 ∧ D 4 2 = 0 ∧ D 6 2 = 0 ∧ D 6 3 = 0 := by
  decide
