-- Prove2me | solution 1 for condExpExceptCoord_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:10:43.597041+00:00
-- url     : https://prove2.me/submissions/0fce6c1c-1f1c-4725-a027-61a70d1db463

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
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ) :
    condExpExceptCoord (μs := μs) i (condExpExceptCoord (μs := μs) i f) =
    condExpExceptCoord (μs := μs) i f := by
  ext x
  simp only [condExpExceptCoord]
  have hinner : ∀ y, ∫ z, f (Function.update (Function.update x i y) i z) ∂(μs i) =
      ∫ z, f (Function.update x i z) ∂(μs i) := by
    intro y
    congr 1 with z
    rw [Function.update_idem]
  simp_rw [hinner]
  rw [integral_const]
  have hprob : (μs i).real Set.univ = 1 := by
    rw [Measure.real, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
  rw [hprob, one_smul]
