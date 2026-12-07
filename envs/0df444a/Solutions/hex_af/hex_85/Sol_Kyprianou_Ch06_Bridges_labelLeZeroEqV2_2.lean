-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.labelLeZeroEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:53.697592+00:00
-- url     : https://prove2.me/submissions/316751d3-7583-4c27-9a1d-1c08632ff3e6

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false
theorem solution
    {E : Type} : {a : NNReal × E | a.1 ≤ 0} = {a : NNReal × E | a.1 = 0} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
