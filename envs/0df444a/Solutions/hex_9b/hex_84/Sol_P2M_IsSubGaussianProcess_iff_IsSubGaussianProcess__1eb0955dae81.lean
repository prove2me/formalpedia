-- Prove2me | solution 1 for P2M_IsSubGaussianProcess_iff_IsSubGaussianProcess__1eb0955dae81
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:19.426095+00:00
-- url     : https://prove2.me/submissions/be228351-08e7-4177-ad58-6b5206028ea2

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
theorem _root_.solution {μ : Measure Ω} {X : A → Ω → ℝ} {σ : ℝ} :
    IsSubGaussianProcess μ X σ ↔ IsSubGaussianProcess' μ X σ :=
  ⟨fun h s t l => h s t l, fun h s t l => h s t l⟩
