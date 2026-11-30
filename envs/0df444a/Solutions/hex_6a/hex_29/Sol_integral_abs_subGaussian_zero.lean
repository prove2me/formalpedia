-- Prove2me | solution 1 for integral_abs_subGaussian_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:07:10.004406+00:00
-- url     : https://prove2.me/submissions/721b0162-be23-4427-bae5-ebfc944e8d00

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Theorems.hex_99.hex_e5.Thm_ae_eq_zero_of_mgf_le_one
import Theorems.hex_7e.hex_09.Thm_integral_abs_eq_zero_of_ae_eq_zero

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ}
    (hY_mgf_le_one : ∀ l : ℝ, μ[fun ω => exp (l * Y ω)] ≤ 1)
    (hY_int_exp : ∀ l : ℝ, Integrable (fun ω => exp (l * Y ω)) μ) :
    ∫ ω, |Y ω| ∂μ = 0 := by
  have hY_ae := ae_eq_zero_of_mgf_le_one
    hY_mgf_le_one
    (fun l _ => hY_int_exp l)
    (fun l _ => hY_int_exp l)
  exact integral_abs_eq_zero_of_ae_eq_zero hY_ae
