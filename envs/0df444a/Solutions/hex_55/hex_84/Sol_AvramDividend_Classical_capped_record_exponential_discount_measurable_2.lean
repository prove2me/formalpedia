-- Prove2me | solution 2 for AvramDividend.Classical.capped_record_exponential_discount_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:43:17.3745+00:00
-- url     : https://prove2.me/submissions/cd88ed78-346c-42b4-a5f8-a91e7ba22201

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.FunProp

open MeasureTheory
open scoped NNReal ENNReal
theorem solution (ε q : ℝ) :
    Measurable (fun t : ℝ≥0 =>
      ENNReal.ofReal ε * ENNReal.ofReal (Real.exp (-(q * (t : ℝ))))) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
