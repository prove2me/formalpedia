-- Prove2me | solution 1 for integrable_ciSup_abs_of_fintype
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:06:16.009015+00:00
-- url     : https://prove2.me/submissions/69c0c9ca-3c0f-412c-8503-d7838b1a97bb

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Theorems.hex_fa.hex_d5.Thm_integrable_ciSup_of_fintype

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Y : ι → Ω → ℝ} {μ : Measure Ω}
    (h_int : ∀ i, Integrable (Y i) μ) :
    Integrable (fun x => ⨆ i, |Y i x|) μ :=
  integrable_ciSup_of_fintype (Y := fun i x => |Y i x|) (fun i => (h_int i).abs)
