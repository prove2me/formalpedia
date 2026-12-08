-- Prove2me | solution 3 for AvramDividend.Classical.capped_record_exponential_discount_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:29.85253+00:00
-- url     : https://prove2.me/submissions/77197530-d7ef-45b0-8007-1ed49821e129

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.FunProp

open MeasureTheory
open scoped NNReal ENNReal
theorem solution (ε q : ℝ) :
    Measurable (fun t : ℝ≥0 =>
      ENNReal.ofReal ε * ENNReal.ofReal (Real.exp (-(q * (t : ℝ))))) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
