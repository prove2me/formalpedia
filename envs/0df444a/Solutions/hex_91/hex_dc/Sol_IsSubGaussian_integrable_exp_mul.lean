-- Prove2me | solution 1 for IsSubGaussian.integrable_exp_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:51:02.948141+00:00
-- url     : https://prove2.me/submissions/bf431f25-b2e9-4378-b530-c86f9c00b1e0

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
namespace IsSubGaussian
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {σ_sq : ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h_sg : IsSubGaussian X σ_sq μ) (t : ℝ) :
    Integrable (fun x => Real.exp (t * X x)) μ := by
  obtain ⟨_, h_mgf⟩ := h_sg
  exact h_mgf.integrable_exp_mul t
end IsSubGaussian
