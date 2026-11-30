-- Prove2me | solution 1 for sub_gaussian_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:36:26.288057+00:00
-- url     : https://prove2.me/submissions/9f11e2b8-93f5-4b02-ab12-92499f151c4e

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {σ_sq : ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h_sg : IsSubGaussian X σ_sq μ) (t : ℝ) :
    Integrable (fun x => Real.exp (t * X x)) μ :=
  h_sg.integrable_exp_mul t
