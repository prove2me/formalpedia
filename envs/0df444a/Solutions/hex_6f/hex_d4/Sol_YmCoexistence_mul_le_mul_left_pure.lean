-- Prove2me | solution 1 for YmCoexistence.mul_le_mul_left_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:23:33.366259+00:00
-- url     : https://prove2.me/submissions/9cd0d137-ad00-4ad9-80e3-b8d0012347fc

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  exact Nat.mul_le_mul_left k h
