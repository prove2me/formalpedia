-- Prove2me | solution 1 for YmActionUniversality.one_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:47:23.755375+00:00
-- url     : https://prove2.me/submissions/9f6eedeb-d573-4311-8b28-b998b39da120

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution (a : Nat) : 1 * a = a := Nat.one_mul a
