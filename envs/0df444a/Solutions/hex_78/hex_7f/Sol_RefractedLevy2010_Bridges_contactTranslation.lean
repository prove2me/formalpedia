-- Prove2me | solution 1 for RefractedLevy2010.Bridges.contactTranslation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:27:13.987658+00:00
-- url     : https://prove2.me/submissions/453cb28b-1230-459c-92b5-70b94f57a7fb

import Mathlib
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set (ℝ × Ω)) (hA : MeasurableSet A) (T : ℝ)
    (hT : ∀ z ∈ A, z.1 ∈ Icc 0 T) :
    Tendsto (fun h : ℝ =>
      (volume.prod P) (A ∩ (fun z : ℝ × Ω => (z.1+h,z.2)) ⁻¹' A)) (𝓝 0)
      (𝓝 ((volume.prod P) A)) := by
  let B (ω : Ω) : Set ℝ := (fun t : ℝ => (t,ω)) ⁻¹' A
  have hB (ω : Ω) : MeasurableSet (B ω) :=
    hA.preimage (measurable_id.prodMk measurable_const)
  have hBT (ω : Ω) : B ω ⊆ Icc 0 T := fun t ht => hT (t,ω) ht
  let e : ℝ → C(ℝ,ℝ) := fun h => ⟨fun t => t+h,continuous_id.add continuous_const⟩
  have he : Continuous e := ContinuousMap.continuous_of_continuous_uncurry e
    (continuous_snd.add continuous_fst)
  have hEm (h : ℝ) : MeasurePreserving (e h) volume volume :=
    measurePreserving_add_right volume h
  have hBfin (ω : Ω) : volume (B ω) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_Icc_lt_top.ne) (measure_mono (hBT ω))
  have hs (ω : Ω) : Tendsto (fun h : ℝ => volume (B ω ∩ (e h) ⁻¹' B ω)) (𝓝 0)
      (𝓝 (volume (B ω))) := by
    have hdiff := tendsto_measure_symmDiff_preimage_nhds_zero (he.tendsto 0)
      (Eventually.of_forall hEm) (hEm 0) (hB ω).nullMeasurableSet (hBfin ω)
    have he0 : (e 0) ⁻¹' B ω = B ω := by ext t; simp [e]
    rw [he0] at hdiff
    have hzero : Tendsto (fun h : ℝ => volume (B ω \ ((e h) ⁻¹' B ω))) (𝓝 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff
        (Eventually.of_forall (fun _ => bot_le))
        (Eventually.of_forall (fun _ => measure_mono (fun _ hz => Or.inr hz)))
    have hsub h : volume (B ω) - volume (B ω \ ((e h) ⁻¹' B ω)) =
        volume (B ω ∩ (e h) ⁻¹' B ω) := by
      exact (ENNReal.eq_sub_of_add_eq' (hBfin ω)
        (measure_inter_add_sdiff (B ω) ((hB ω).preimage (hEm h).measurable))).symm
    have H := ENNReal.Tendsto.sub (tendsto_const_nhds (x := volume (B ω))) hzero (Or.inl (hBfin ω))
    simpa only [hsub,tsub_zero] using H
  have hAi (h : ℝ) : MeasurableSet (A ∩ (fun z : ℝ × Ω => (z.1+h,z.2)) ⁻¹' A) :=
    hA.inter (hA.preimage ((measurable_fst.add measurable_const).prodMk measurable_snd))
  simp only [Measure.prod_apply_symm (hAi _),Measure.prod_apply_symm hA]
  apply tendsto_lintegral_filter_of_dominated_convergence (bound := fun _ => volume (Icc (0 : ℝ) T))
  · exact Eventually.of_forall fun h => measurable_measure_prodMk_right (hAi h)
  · exact Eventually.of_forall fun h => Eventually.of_forall fun ω =>
      measure_mono (fun t ht => hBT ω ht.1)
  · simpa using (measure_Icc_lt_top : volume (Icc (0 : ℝ) T) < ⊤).ne
  · exact Eventually.of_forall hs
