-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalOfRealExpNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:24:44.645258+00:00
-- url     : https://prove2.me/submissions/9e3f5da1-e2ea-4b4c-9627-34bae7057030

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (q t : Real) :
    0 ≤ ENNReal.ofReal (Real.exp (-q * t)) := by
  exact bot_le
