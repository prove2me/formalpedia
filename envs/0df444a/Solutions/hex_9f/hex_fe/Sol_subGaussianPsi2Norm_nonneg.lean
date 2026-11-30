-- Prove2me | solution 1 for subGaussianPsi2Norm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:05:21.400983+00:00
-- url     : https://prove2.me/submissions/b0eab124-ad69-40e5-9e10-ac41d356d3f4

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
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure Ω} (hfin : HasFiniteSubGaussianPsi2Norm X μ) :
    0 ≤ subGaussianPsi2Norm X μ := by
  exact le_csInf hfin fun K hK => hK.1.le
