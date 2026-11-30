-- Prove2me | solution 1 for subGaussian_tail_bound_one_sided
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:06:30.490587+00:00
-- url     : https://prove2.me/submissions/5d4a5a76-12b3-4892-8dbe-19d52037567a

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Theorems.hex_01.hex_cc.Thm_chernoff_bound_subGaussian


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : IsSubGaussianProcess μ X σ)
    (s t : A) (u : ℝ) (hu : 0 < u) (hd : 0 < dist s t)
    (h_int : ∀ l : ℝ, Integrable (fun ω => exp (l * (X s ω - X t ω))) μ) :
    (μ {ω | X s ω - X t ω ≥ u}).toReal ≤ exp (-u^2 / (2 * σ^2 * (dist s t)^2)) := by
  have hσd : 0 < σ * dist s t := mul_pos hσ hd
  have h_sgb : ∀ l : ℝ, cgf (fun ω => X s ω - X t ω) μ l ≤ l^2 * (σ * dist s t)^2 / 2 := by
    intro l
    unfold cgf mgf
    have h_mgf_bound : μ[fun ω => exp (l * (X s ω - X t ω))] ≤ exp (l^2 * (σ * dist s t)^2 / 2) := by
      calc μ[fun ω => exp (l * (X s ω - X t ω))]
        _ ≤ exp (l^2 * σ^2 * (dist s t)^2 / 2) := hX s t l
        _ = exp (l^2 * (σ * dist s t)^2 / 2) := by ring_nf
    have h_mgf_pos : 0 < mgf (fun ω => X s ω - X t ω) μ l := mgf_pos (h_int l)
    calc log (μ[fun ω => exp (l * (X s ω - X t ω))])
      _ ≤ log (exp (l^2 * (σ * dist s t)^2 / 2)) := log_le_log h_mgf_pos h_mgf_bound
      _ = l^2 * (σ * dist s t)^2 / 2 := log_exp _
  have h_result := chernoff_bound_subGaussian hσd hu h_sgb h_int
  have h_eq : -u^2 / (2 * σ^2 * (dist s t)^2) = -u^2 / (2 * (σ * dist s t)^2) := by
    rw [mul_pow]; ring
  rw [h_eq]
  exact h_result
