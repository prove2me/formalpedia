-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.right_continuous_population_kernel_mean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:50:48.258062+00:00
-- url     : https://prove2.me/submissions/74d1df72-9bfc-418d-8752-396878693985

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Time → Ω → Mass) (hm : ∀ t, Measurable (Y t))
    (hR : ∀ᵐ w ∂P, ∀ t : Time, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (G : Mass → ℝ) (hG : Continuous G) (B : ℝ) (hB : ∀ z, ‖G z‖ ≤ B) (t : ℝ) :
    ContinuousWithinAt (fun s : ℝ => ∫ w, G (Y (Real.toNNReal s) w) ∂P) (Ici t) t := by
  have he : Tendsto Real.toNNReal (𝓝[Ici t] t) (𝓝[Ici t.toNNReal] t.toNNReal) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_real_toNNReal.continuousAt.continuousWithinAt,
      (show ∀ᶠ s in 𝓝[Ici t] t, s ∈ Ici t from self_mem_nhdsWithin).mono
        (fun s hs => Real.toNNReal_mono hs)⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : Ω => B)
  · exact Eventually.of_forall fun s =>
      (hG.measurable.comp (hm (Real.toNNReal s))).aestronglyMeasurable
  · exact Eventually.of_forall fun s => Eventually.of_forall fun w => hB _
  · exact integrable_const _
  · filter_upwards [hR] with w hw
    exact (hG.tendsto _).comp ((hw t.toNNReal).tendsto.comp he)
