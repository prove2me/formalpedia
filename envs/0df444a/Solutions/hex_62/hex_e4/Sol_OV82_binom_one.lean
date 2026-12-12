-- Prove2me | solution 1 for OV82.binom_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:36:56.208356+00:00
-- url     : https://prove2.me/submissions/5dff9284-f613-4ce2-abad-5153a0056bcf

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => simp [binom]
  | succ n ih =>
    have : binom (n+1) 1 = binom n 0 + binom n 1 := by simp [binom]
    rw [this, ih]; simp [binom]; omega
