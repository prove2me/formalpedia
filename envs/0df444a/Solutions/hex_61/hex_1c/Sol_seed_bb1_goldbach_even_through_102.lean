-- Prove2me | solution 1 for seed_bb1_goldbach_even_through_102
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:11:16.547039+00:00
-- url     : https://prove2.me/submissions/ae2449dc-eb7c-4d07-b8d8-1302697a247b

import Mathlib
import Definitions.hex_ff.hex_cd.Def_seed_bb1_progress_core
open SeedBB1Progress

theorem solution (n : Nat) (hn : 4 ≤ n)
    (hmax : n ≤ 102) (he : Even n) :
    SeedGoldbachBB.pairExists n = true := by
  interval_cases n <;> first | (exfalso; revert he; decide) | decide +kernel
