-- Prove2me | solution 1 for RademacherApprox.rademacherSum_expectation_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:13:38.680363+00:00
-- url     : https://prove2.me/submissions/c7941637-0e06-4ae2-8334-f27ed8325abc

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import Mathlib.Probability.Moments.Variance
import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Theorems.hex_93.hex_4e.Thm_RademacherApprox_IsRademacher_expectation_zero
import Theorems.hex_ff.hex_f0.Thm_RademacherApprox_IndepRademacherSeq_integrable

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open RademacherApprox
variable {Ω : Type*} [MeasurableSpace Ω]
variable (Ω : Type*) [MeasurableSpace Ω]
variable {Ω}
variable {P : ProbabilityMeasure Ω}
namespace RademacherApprox
theorem _root_.solution (seq : IndepRademacherSeq Ω P) (n : ℕ) :
    ∫ ω, rademacherSum seq.ε n ω ∂(↑P) = 0 := by
  unfold rademacherSum
  rw [MeasureTheory.integral_const_mul]
  -- Each ε_i has expectation 0, so the sum has expectation 0
  have h_sum_zero : ∫ ω, (∑ i : Fin n, seq.ε i ω) ∂(↑P) = 0 := by
    rw [integral_finsetSum Finset.univ]
    · apply Finset.sum_eq_zero
      intro i _
      exact (seq.isRademacher i).expectation_zero (seq.measurable i)
    · intro i _
      exact seq.integrable i
  rw [h_sum_zero, mul_zero]
end RademacherApprox
