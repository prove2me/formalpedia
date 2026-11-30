-- Prove2me | solution 1 for hasDerivAt_integral_mul_of_continuousOn_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:51.741083+00:00
-- url     : https://prove2.me/submissions/f8676609-7705-4794-a46b-a27d1a1dd92f

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral

set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory Set
open scoped Topology
variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem _root_.solution
    [TopologicalSpace α] [BorelSpace α] [T2Space α]
    {μ : Measure α} {K : Set α} (hK : IsCompact K)
    {g : α → ℂ} (hg : IntegrableOn g K μ)
    {U : Set ℂ} (hU : IsOpen U) {x : ℂ} (hx : x ∈ U)
    {F F' : ℂ → α → ℂ}
    (hF : ContinuousOn (fun p : ℂ × α => F p.1 p.2) (U ×ˢ K))
    (hF' : ContinuousOn (fun p : ℂ × α => F' p.1 p.2) (U ×ˢ K))
    (hd : ∀ z ∈ U, ∀ a ∈ K, HasDerivAt (fun w => F w a) (F' z a) z) :
    HasDerivAt (fun z => ∫ a in K, g a * F z a ∂μ)
      (∫ a in K, g a * F' x a ∂μ) x := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hc : IsCompact (Metric.closedBall x r ×ˢ K) := (isCompact_closedBall _ _).prod hK
  obtain ⟨M, hM⟩ := hc.bddAbove_image
    (hF'.mono (Set.prod_mono hball Subset.rfl)).norm
  have hslice {z : ℂ} (hz : z ∈ U) : ContinuousOn (F z) K :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun a ha => ⟨hz, ha⟩)
  have hslice' {z : ℂ} (hz : z ∈ U) : ContinuousOn (F' z) K :=
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn (fun a ha => ⟨hz, ha⟩)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ.restrict K) (F := fun z a => g a * F z a)
    (F' := fun z a => g a * F' z a) (bound := fun a => ‖g a‖ * M)
    (Metric.closedBall_mem_nhds x hr) ?_ (hg.mul_continuousOn (hslice hx) hK)
    (hg.mul_continuousOn (hslice' hx) hK).aestronglyMeasurable ?_
    (hg.norm.mul_const M) ?_).2
  · filter_upwards [hU.eventually_mem hx] with z hz
    exact (hg.mul_continuousOn (hslice hz) hK).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
    intro z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (hM (mem_image_of_mem (fun p : ℂ × α => ‖F' p.1 p.2‖)
        (show (z, a) ∈ Metric.closedBall x r ×ˢ K from ⟨hz, ha⟩))) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
    intro z hz
    exact (hd z (hball hz) a ha).const_mul (g a)
