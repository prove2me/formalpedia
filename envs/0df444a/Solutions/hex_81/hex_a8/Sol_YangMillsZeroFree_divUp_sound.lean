-- Prove2me | solution 1 for YangMillsZeroFree.divUp_sound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:57:54.386127+00:00
-- url     : https://prove2.me/submissions/e332afe7-ac1a-44be-bed7-1bd2c639c666

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution (a b : Nat) (hb : 0 < b) : a * S ≤ divUp a b * b := by
  unfold divUp
  have h := Nat.div_add_mod (a * S + b - 1) b
  have h2 := Nat.mod_lt (a * S + b - 1) hb
  generalize (a * S + b - 1) / b = q at *
  generalize (a * S + b - 1) % b = r at *
  rw [Nat.mul_comm] at h
  omega
