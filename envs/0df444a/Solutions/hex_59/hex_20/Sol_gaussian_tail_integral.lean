-- Prove2me | solution 1 for gaussian_tail_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:06:36.542337+00:00
-- url     : https://prove2.me/submissions/3a958196-c880-4b67-a89a-274b3ef01bae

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
theorem _root_.solution {τ : ℝ} (hτ : 0 < τ) :
    ∫ r in Ioi (0 : ℝ), 2 * exp (-r^2 / (2 * τ^2)) = τ * sqrt (2 * π) := by
  have h1 : ∫ r in Ioi (0 : ℝ), 2 * exp (-r^2 / (2 * τ^2)) =
      2 * ∫ r in Ioi (0 : ℝ), exp (-r^2 / (2 * τ^2)) := integral_const_mul 2 _
  have key : ∀ r : ℝ, -r^2 / (2 * τ^2) = -(1 / (2 * τ^2)) * r^2 := fun r => by field_simp
  have h2 : ∫ r in Ioi (0 : ℝ), exp (-r^2 / (2 * τ^2)) =
      ∫ r in Ioi (0 : ℝ), exp (-(1 / (2 * τ^2)) * r^2) := by
    congr 1 with r; rw [key r]
  rw [h1, h2, integral_gaussian_Ioi (1 / (2 * τ^2))]
  have h_simp : π / (1 / (2 * τ^2)) = π * (2 * τ^2) := by
    rw [one_div, div_inv_eq_mul]
  rw [h_simp]
  have h3 : sqrt (π * (2 * τ^2)) = τ * sqrt (2 * π) := by
    rw [show π * (2 * τ^2) = (2 * π) * τ^2 by ring,
        sqrt_mul (by positivity : 0 ≤ 2 * π), sqrt_sq (le_of_lt hτ), mul_comm]
  linarith [h3, sqrt_nonneg (2 * π), hτ]
