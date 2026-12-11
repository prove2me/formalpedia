-- Prove2me | solution 1 for BarbaEhlichWojtas.zEval_zNeg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:47:34.824813+00:00
-- url     : https://prove2.me/submissions/5bba92a1-3082-4e4d-ac18-17e6dce672a5

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (a : ZPair) : zEval (zNeg a) = -(zEval a) := by
  simp [zEval, zNeg]; omega
