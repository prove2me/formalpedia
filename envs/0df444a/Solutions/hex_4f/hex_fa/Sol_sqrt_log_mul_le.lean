-- Prove2me | solution 1 for sqrt_log_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:51.2315+00:00
-- url     : https://prove2.me/submissions/b3f13370-a7fd-46b8-a38f-37fb06261379

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.sqrt (Real.log (a * b)) ≤ Real.sqrt (Real.log a) + Real.sqrt (Real.log b) := by
  by_cases ha2 : a ≤ 1
  · have ha1 : a = 1 := le_antisymm ha2 ha
    simp [ha1]
  by_cases hb2 : b ≤ 1
  · have hb1 : b = 1 := le_antisymm hb2 hb
    simp [hb1]
  push Not at ha2 hb2
  -- log(a*b) = log a + log b
  have hlog_mul : Real.log ((a : ℝ) * (b : ℝ)) = Real.log (a : ℝ) + Real.log (b : ℝ) := by
    apply Real.log_mul
    · exact Nat.cast_ne_zero.mpr (by omega : a ≠ 0)
    · exact Nat.cast_ne_zero.mpr (by omega : b ≠ 0)
  rw [hlog_mul]
  -- √(x + y) ≤ √x + √y for x, y ≥ 0 (this follows from squaring both sides)
  have hlog_a_nonneg : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by norm_cast)
  have hlog_b_nonneg : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by norm_cast)
  -- Use √(x + y) ≤ √x + √y which holds when x, y ≥ 0
  -- Proof: √(x + y)² = x + y ≤ x + 2√(xy) + y = (√x + √y)²
  have key : Real.log (a : ℝ) + Real.log (b : ℝ) ≤
      (Real.sqrt (Real.log a) + Real.sqrt (Real.log b))^2 := by
    have hsq_a : Real.sqrt (Real.log (a : ℝ))^2 = Real.log (a : ℝ) := Real.sq_sqrt hlog_a_nonneg
    have hsq_b : Real.sqrt (Real.log (b : ℝ))^2 = Real.log (b : ℝ) := Real.sq_sqrt hlog_b_nonneg
    have hsq : (Real.sqrt (Real.log (a : ℝ)) + Real.sqrt (Real.log (b : ℝ)))^2 =
        Real.log (a : ℝ) + 2 * Real.sqrt (Real.log (a : ℝ)) * Real.sqrt (Real.log (b : ℝ)) + Real.log (b : ℝ) := by
      ring_nf
      rw [hsq_a, hsq_b]
    rw [hsq]
    have h_cross_nonneg : 0 ≤ 2 * Real.sqrt (Real.log (a : ℝ)) * Real.sqrt (Real.log (b : ℝ)) := by positivity
    linarith
  calc Real.sqrt (Real.log (a : ℝ) + Real.log (b : ℝ))
    _ ≤ Real.sqrt ((Real.sqrt (Real.log a) + Real.sqrt (Real.log b))^2) := Real.sqrt_le_sqrt key
    _ = |Real.sqrt (Real.log a) + Real.sqrt (Real.log b)| := Real.sqrt_sq_eq_abs _
    _ = Real.sqrt (Real.log a) + Real.sqrt (Real.log b) := abs_of_nonneg (by positivity)
