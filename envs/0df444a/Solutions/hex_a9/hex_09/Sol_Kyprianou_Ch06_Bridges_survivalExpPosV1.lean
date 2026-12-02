-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalExpPosV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:22:32.371211+00:00
-- url     : https://prove2.me/submissions/00906c0c-76bc-4469-a87c-a89f77c504cb

import Mathlib
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

theorem solution
    (q s : Real) : 0 < Real.exp (-q * s) := by
  exact Real.exp_pos _
