-- Prove2me | solution 1 for CVQKD.Amplitude.synthesis_sub_ae
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:36.712507+00:00
-- url     : https://prove2.me/submissions/c6f52eb1-db7d-4a8a-93e4-19cf00b673fc

import Definitions.hex_ef.hex_b6.Def_CVQKD_Amplitude_Fields
import Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral

noncomputable section

/-! Coherent synthesis of explicitly aligned Hilbert fields. The common
exceptional set consists of square-integrable fibers; operator order is then
proved for every vector on each such fiber. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder
open CVQKD
open CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {H X Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
omit [CompleteSpace H]

theorem solution [SFinite μ] [SFinite ν]
    {a : X → ℂ} {f g : X × Y → H} (ha : MemLp a 2 μ)
    (hf : MemLp f 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν)) :
    synthesis a (f-g) μ =ᵐ[ν] synthesis a f μ - synthesis a g μ := by
  filter_upwards [memLp_fiber_right hf, memLp_fiber_right hg] with y hfy hgy
  change (∫ x, a x • (f (x,y) - g (x,y)) ∂μ) = _
  simp only [smul_sub]
  exact integral_sub (integrable_coefficient_smul ha hfy) (integrable_coefficient_smul ha hgy)
