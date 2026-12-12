-- Prove2me | solution 2 for OV82.binom_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:40:11.416949+00:00
-- url     : https://prove2.me/submissions/8ca59aa9-0328-40dd-a860-4a0e98265050

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change binom m 0 + binom m 1 = m + 1
    rw [ih]
    have h0 : binom m 0 = 1 := by cases m <;> rfl
    rw [h0]; omega
