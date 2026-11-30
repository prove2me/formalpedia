-- Prove2me | solution 1 for condExpExceptCoord_sub_self_integral_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:32.130125+00:00
-- url     : https://prove2.me/submissions/ca5005b4-5f36-4541-ba67-606c22463145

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
variable (i : Fin n) (f : (Fin n → Ω) → ℝ)
theorem _root_.solution (x : Fin n → Ω)
    (hf_slice : Integrable (fun y => f (Function.update x i y)) (μs i)) :
    ∫ y, (f (Function.update x i y) - condExpExceptCoord (μs := μs) i f (Function.update x i y)) ∂(μs i) = 0 := by
  simp only [condExpExceptCoord]
  rw [integral_sub]
  · simp_rw [Function.update_idem]
    rw [integral_const, probReal_univ, one_smul]
    exact sub_self _
  · exact hf_slice
  · simp_rw [Function.update_idem]; exact integrable_const _
