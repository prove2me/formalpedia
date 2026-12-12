-- Prove2me | solution 1 for Airr_8Q9A9K.int_add_emod_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:20:59.798931+00:00
-- url     : https://prove2.me/submissions/358c4845-72d3-4392-9c3f-38038d9176f1

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K

open Airr_8Q9A9K

theorem solution {a a' b b' m : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) :
    (a + b) % m = (a' + b') % m := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]
