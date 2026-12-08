-- Prove2me | solution 2 for AvramDividend.Classical.avram_bvb_uniform_nojump_exact_discounted_time_compensator_integral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:23.446339+00:00
-- url     : https://prove2.me/submissions/452e7d53-0c5f-464c-82fc-db8f77cea122

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory intervalIntegral Real
theorem solution (T : ℝ) :
    (∫ t in (0 : ℝ)..T, Real.exp (-t)) =
      1 - Real.exp (-T) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
