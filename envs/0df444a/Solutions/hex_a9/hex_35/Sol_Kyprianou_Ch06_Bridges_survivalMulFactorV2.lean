-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalMulFactorV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:48:01.614679+00:00
-- url     : https://prove2.me/submissions/a0c5b7fe-f3d1-4cd7-9be4-34393e05cb00

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (q s t : Real) :
    ENNReal.ofReal (Real.exp (-q * (s + t))) = ENNReal.ofReal (Real.exp (-q * s)) * ENNReal.ofReal (Real.exp (-q * t)) := by
  have h : -q * (s + t) = (-q * s) + (-q * t) := by ring
  rw [h, Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
