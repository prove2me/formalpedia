-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.actualHorizonPushforward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:59:10.244489+00:00
-- url     : https://prove2.me/submissions/2ebbd93a-77a4-4c92-b255-4441a217f652

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- After the added a.e.-measurability requirement, the source clock's
pushforward is a genuine probability measure with the required finite
survival law, including the q=0 case of a.s. infinite horizon. -/
theorem solution {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (q : ℝ) (e : E → WithTop ℝ≥0)
    (he : AEMeasurable e ν) (hE : Kyprianou.Ch09.B1.ExponentialHorizon ν q e) :
    IsProbabilityMeasure (ν.map e) ∧
      ∀ s : ℝ≥0, (ν.map e) (Ioi (s : WithTop ℝ≥0)) =
        ENNReal.ofReal (Real.exp (-q * (s : ℝ))) := by
  refine ⟨Measure.isProbabilityMeasure_map he, ?_⟩
  intro s
  rw [Measure.map_apply_of_aemeasurable he measurableSet_Ioi]
  rcases hE with ⟨rfl, htop⟩ | ⟨hq, hsurv⟩
  · have hEv : ∀ᵐ η ∂ν, η ∈ e ⁻¹' Ioi (s : WithTop ℝ≥0) :=
      htop.mono fun η hη => by simpa only [mem_preimage, mem_Ioi, hη] using WithTop.coe_lt_top s
    have hnull : ν (Set.univ \ e ⁻¹' Ioi (s : WithTop ℝ≥0)) = 0 := by
      rw [show Set.univ \ e ⁻¹' Ioi (s : WithTop ℝ≥0) =
        {η | η ∉ e ⁻¹' Ioi (s : WithTop ℝ≥0)} by ext η; simp]
      exact ae_iff.mp hEv
    rw [measure_eq_measure_of_null_sdiff (subset_univ _) hnull, measure_univ]
    simp
  · exact hsurv s
