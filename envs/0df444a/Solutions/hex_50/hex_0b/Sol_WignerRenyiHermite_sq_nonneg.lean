-- Prove2me | solution 1 for WignerRenyiHermite.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:22:05.992473+00:00
-- url     : https://prove2.me/submissions/e966bebe-febb-44f2-a9e1-e63065596add

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (x : Int) : 0 ≤ x * x := by cases Int.le_total 0 x with | inl h => exact Int.mul_nonneg h h | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
