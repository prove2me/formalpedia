-- Prove2me | solution 2 for OV82.altSign_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:42:36.178679+00:00
-- url     : https://prove2.me/submissions/3d4aaa82-7171-481e-b700-89bc9776ab80

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (k : Nat) : altSign k * altSign k = 1 := by
  unfold altSign
  split <;> decide
