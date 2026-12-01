-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.coeLtV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:48:22.999174+00:00
-- url     : https://prove2.me/submissions/d9abaf94-9697-4b4b-82c1-50a0f995e6b7

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (s t : NNReal) (h : s < t) : (s : WithTop NNReal) < (t : WithTop NNReal) := by
  exact WithTop.coe_lt_coe.mpr h
