-- Prove2me | solution 1 for YmActionUniversality.mul_assoc_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:48:41.314208+00:00
-- url     : https://prove2.me/submissions/f6031990-93aa-4ac8-9032-4789df51da7d

theorem solution (a b c : Nat) : (a * b) * c = a * (b * c) := Nat.mul_assoc a b c
