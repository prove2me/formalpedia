-- Prove2me | solution 1 for exists_hasSubGaussianPsi2Bound_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:05:24.222944+00:00
-- url     : https://prove2.me/submissions/60dc0f7e-b843-47fc-afa9-f71c9b07e654

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {R : ℝ}
    (hfin : HasFiniteSubGaussianPsi2Norm X μ)
    (hR : subGaussianPsi2Norm X μ < R) :
    ∃ K : ℝ, HasSubGaussianPsi2Bound X μ K ∧ K < R := by
  let S : Set ℝ := {K : ℝ | HasSubGaussianPsi2Bound X μ K}
  have hne : S.Nonempty := hfin
  by_contra h
  push Not at h
  have hR_le : R ≤ sInf S := le_csInf hne fun K hK => h K hK
  exact not_lt_of_ge hR_le (by simpa [subGaussianPsi2Norm, S] using hR)
