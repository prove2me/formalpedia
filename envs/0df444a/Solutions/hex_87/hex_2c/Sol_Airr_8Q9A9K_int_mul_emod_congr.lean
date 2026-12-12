-- Prove2me | solution 1 for Airr_8Q9A9K.int_mul_emod_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:21:16.365763+00:00
-- url     : https://prove2.me/submissions/082e86bf-ea73-44f8-bb96-827428ba44a1

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K

open Airr_8Q9A9K

theorem solution {a a' b b' m : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) :
    (a * b) % m = (a' * b') % m := by
  rw [Int.mul_emod, ha, hb, ← Int.mul_emod]
