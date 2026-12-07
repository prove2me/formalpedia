-- Prove2me | solution 2 for FeynmanKac.discount_at_start
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:06:50.185817+00:00
-- url     : https://prove2.me/submissions/1d773f7d-dff9-4c4e-85a4-8d89be584c0f

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
theorem solution
    {Ω : Type*} (X : ℝ → Ω → ℝ) (V : ℝ → ℝ → ℝ)
    (t : ℝ) (ω : Ω) :
    Real.exp (-(∫ r in t..t, V (X r ω) r)) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
