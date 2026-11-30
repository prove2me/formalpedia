-- Prove2me | solution 1 for variance_ge_two_cov_sub_variance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:42.303215+00:00
-- url     : https://prove2.me/submissions/76db7eab-f57b-4d53-a024-c4bf6f39ed1e

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
theorem _root_.solution {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsFiniteMeasure μ] {Y T : Ω' → ℝ} (hY : MemLp Y 2 μ) (hT : MemLp T 2 μ) :
    variance Y μ ≥ 2 * covariance Y T μ - variance T μ := by
  have h := variance_nonneg (Y - T) μ
  rw [variance_sub hY hT] at h
  linarith
