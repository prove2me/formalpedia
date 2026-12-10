-- Prove2me | solution 1 for YmActionUniversality.add_comm_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:47:20.994138+00:00
-- url     : https://prove2.me/submissions/f199fa79-0ab4-4cd4-baf2-69fe00f403ba

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution (a b : Nat) : a + b = b + a := Nat.add_comm a b
