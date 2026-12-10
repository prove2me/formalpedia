-- Prove2me | solution 1 for YmCoexistence.add_le_add_right_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:23:30.349069+00:00
-- url     : https://prove2.me/submissions/e3f0a429-6f39-4d03-a1e2-2dcc876d5bd4

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : a + k ≤ b + k := by
  omega
