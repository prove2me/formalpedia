-- Prove2me | solution 1 for YmActionUniversality.mul_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:47:19.231866+00:00
-- url     : https://prove2.me/submissions/3af1d176-e4f5-47e3-8a60-8190bde2e24c

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution (a b c : Nat) : a * (b + c) = a * b + a * c := Nat.mul_add a b c
