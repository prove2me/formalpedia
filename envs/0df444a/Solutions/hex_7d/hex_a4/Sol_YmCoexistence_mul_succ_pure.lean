-- Prove2me | solution 1 for YmCoexistence.mul_succ_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:22:05.218063+00:00
-- url     : https://prove2.me/submissions/bfda9a8f-ded5-4c90-938c-1985585bd032

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a b : Nat) : a * Nat.succ b = a * b + a := by
  exact Nat.mul_succ a b
