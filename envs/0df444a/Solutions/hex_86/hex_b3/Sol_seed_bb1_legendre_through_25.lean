-- Prove2me | solution 1 for seed_bb1_legendre_through_25
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:11:19.545764+00:00
-- url     : https://prove2.me/submissions/6784610d-eb84-44b3-bfbf-f89f443a87cd

import Mathlib
import Definitions.hex_ff.hex_cd.Def_seed_bb1_progress_core
open SeedBB1Progress

theorem solution (n : Nat) (hn : 1 ≤ n) (hmax : n ≤ 25) :
    legendreBit n = true := by
  interval_cases n <;> decide +kernel
