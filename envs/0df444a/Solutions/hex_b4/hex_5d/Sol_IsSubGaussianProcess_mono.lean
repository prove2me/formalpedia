-- Prove2me | solution 1 for IsSubGaussianProcess.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:55:53.818145+00:00
-- url     : https://prove2.me/submissions/024fae08-8d94-4bb3-8e0c-e3b4e5b86dab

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
namespace IsSubGaussianProcess
theorem _root_.solution {μ : Measure Ω} {X : A → Ω → ℝ} {σ σ' : ℝ}
    (h : IsSubGaussianProcess μ X σ) (hσ : 0 ≤ σ) (hσ' : σ ≤ σ') :
    IsSubGaussianProcess μ X σ' := by
  intro s t l
  calc μ[fun ω => exp (l * (X s ω - X t ω))]
    _ ≤ exp (l^2 * σ^2 * (dist s t)^2 / 2) := h s t l
    _ ≤ exp (l^2 * σ'^2 * (dist s t)^2 / 2) := by
        apply exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact sq_le_sq' (by linarith) hσ'
end IsSubGaussianProcess
