-- Prove2me | solution 2 for YmCoexistence.mul_succ_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:24:13.843359+00:00
-- url     : https://prove2.me/submissions/3e1719d3-cb6a-4125-9a55-6e07cf46750d

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a b : Nat) : a * Nat.succ b = a * b + a := rfl
