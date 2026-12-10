-- Prove2me | solution 1 for YmCoexistence.zero_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:21:47.109677+00:00
-- url     : https://prove2.me/submissions/5f1bda73-4735-453b-9ff4-d008ab5245ae

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a : Nat) : 0 * a = 0 := by
  simp
