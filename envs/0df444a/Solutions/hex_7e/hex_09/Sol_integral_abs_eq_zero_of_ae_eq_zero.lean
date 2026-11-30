-- Prove2me | solution 1 for integral_abs_eq_zero_of_ae_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:06:43.922072+00:00
-- url     : https://prove2.me/submissions/ca56dffb-1e41-4316-9391-6e2a2361cd21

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
theorem _root_.solution {μ : Measure Ω} {Y : Ω → ℝ}
    (hY_ae : Y =ᵐ[μ] (fun _ => 0)) : ∫ ω, |Y ω| ∂μ = 0 := by
  have h_ae : (fun ω => |Y ω|) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    filter_upwards [hY_ae] with ω hω
    simp [hω]
  rw [integral_congr_ae h_ae, integral_zero]
