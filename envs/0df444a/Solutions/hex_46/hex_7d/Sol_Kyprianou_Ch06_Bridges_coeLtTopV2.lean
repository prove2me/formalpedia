-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.coeLtTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:33:39.605547+00:00
-- url     : https://prove2.me/submissions/3309b689-af63-4088-862b-0e0b65c4806d

import Mathlib
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution
    (s : NNReal) : (s : WithTop NNReal) < ⊤ := by
  exact WithTop.coe_lt_top s
