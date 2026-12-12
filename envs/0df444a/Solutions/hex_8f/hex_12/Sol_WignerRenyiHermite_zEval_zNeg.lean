-- Prove2me | solution 1 for WignerRenyiHermite.zEval_zNeg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:23:57.147234+00:00
-- url     : https://prove2.me/submissions/0a714e72-ce57-4807-8a18-c5075bf64cf8

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (a : ZPair) : zEval (zNeg a) = -(zEval a) := by
  simp [zEval, zNeg]; omega
