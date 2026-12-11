-- Prove2me | solution 2 for YangMillsZeroFree.divUp_sound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:59:26.366552+00:00
-- url     : https://prove2.me/submissions/82daaf95-18da-483e-8f9d-99628c6df335

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution (a b : Nat) (hb : 0 < b) : a * S ≤ divUp a b * b := by
  unfold divUp
  have hmod := Nat.div_add_mod (a * S + b - 1) b
  have hlt := Nat.mod_lt (a * S + b - 1) hb
  rw [Nat.mul_comm b] at hmod
  omega
