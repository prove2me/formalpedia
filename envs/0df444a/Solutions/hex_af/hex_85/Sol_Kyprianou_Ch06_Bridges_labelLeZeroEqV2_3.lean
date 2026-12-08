-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.labelLeZeroEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:40.723768+00:00
-- url     : https://prove2.me/submissions/1c1301af-535e-4d85-92fe-eed4defddbbf

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false
theorem solution
    {E : Type} : {a : NNReal × E | a.1 ≤ 0} = {a : NNReal × E | a.1 = 0} := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
