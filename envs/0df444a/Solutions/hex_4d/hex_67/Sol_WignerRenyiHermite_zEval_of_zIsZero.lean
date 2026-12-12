-- Prove2me | solution 1 for WignerRenyiHermite.zEval_of_zIsZero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:24:36.333459+00:00
-- url     : https://prove2.me/submissions/aea822e8-041c-4d7a-97bd-8fad22d77d1c

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution {a : ZPair} (h : zIsZero a = true) : zEval a = 0 := by
  have heq : a.pos = a.neg := Nat.eq_of_beq_eq_true h
  simp [zEval, heq]
