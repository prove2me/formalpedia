-- Prove2me | solution 1 for YmActionUniversality.add_le_add_left_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:49:36.469126+00:00
-- url     : https://prove2.me/submissions/308522ba-53c8-43fd-ba01-62fa35bcd04d

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : k + a ≤ k + b := Nat.add_le_add_left h k
