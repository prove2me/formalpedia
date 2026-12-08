-- Prove2me | solution 1 for Kyprianou.Ch10.Round21.scaleZ_basic_ch10
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T03:37:46.231664+00:00
-- url     : https://prove2.me/submissions/aaeabf8a-0c05-429d-ac73-96ee2f57b955

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The Chapter 9 scale base, transplanted to the Chapter 10 scale function.
Chapter 9 writes the scale function as
`1 + q * ∫ y in (0:ℝ)..(max x 0), W y`, Chapter 10 as
`1 + q * ∫ s in Set.Icc 0 x, W (toNNReal s) ∂ volume`.  Since the Chapter 10
time is nonnegative, `max x 0 = x` and the two formulas are the same
expression: the transplant is a definitional equality, not a theorem. -/
theorem solution :
    ∀ (q : Time) (W : Time → ℝ) (x : Time),
      Kyprianou.Ch10.StageD.scaleZ q W x =
        1 + (q : ℝ) * ∫ s in Set.Icc (0 : ℝ) (max (x : ℝ) 0),
          W (Real.toNNReal s) ∂ (volume : Measure ℝ) := by
  intro q W x
  rw [Kyprianou.Ch10.StageD.scaleZ]
  rw [max_eq_left (NNReal.coe_nonneg x)]
