-- Prove2me | solution 1 for OV82.altSign_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:39:53.524738+00:00
-- url     : https://prove2.me/submissions/c8fd844c-ec9c-4e4c-9499-3309fbd3db95

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (k : Nat) : altSign k * altSign k = 1 := by
  unfold altSign
  split <;> decide
