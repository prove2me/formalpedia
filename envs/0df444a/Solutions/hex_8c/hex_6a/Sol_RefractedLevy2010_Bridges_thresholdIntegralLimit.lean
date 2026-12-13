-- Prove2me | solution 1 for RefractedLevy2010.Bridges.thresholdIntegralLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:14:57.765486+00:00
-- url     : https://prove2.me/submissions/0c04b376-07aa-4783-8a3c-6534844ff775

import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology

theorem solution (u : ℕ → ℝ → ℝ) (v : ℝ → ℝ) (b T : ℝ)
    (hu : ∀ n, Measurable (u n))
    (hlim : ∀ᵐ s ∂(volume.restrict (uIoc (0 : ℝ) T)),
      Tendsto (fun n => u n s) atTop (𝓝 (v s)))
    (hne : ∀ᵐ s ∂(volume.restrict (uIoc (0 : ℝ) T)), v s ≠ b) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..T, if b < u n s then (1 : ℝ) else 0)
      atTop (𝓝 (∫ s in (0 : ℝ)..T, if b < v s then (1 : ℝ) else 0)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun n =>
      ((measurable_const : Measurable fun _ : ℝ => (1 : ℝ)).ite
        (measurableSet_lt measurable_const (hu n)) measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun s _ => ?_
    by_cases h : b < u n s <;> simp [h]
  · exact intervalIntegrable_const
  · rw [ae_restrict_iff' measurableSet_uIoc] at hlim hne
    filter_upwards [hlim, hne] with s hs hn hm
    have hs := hs hm
    have hn := hn hm
    rcases lt_or_gt_of_ne hn with h | h
    · have H : ∀ᶠ n in atTop, u n s < b := (tendsto_order.mp hs).2 b h
      simp only [if_neg h.not_gt]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [H] with n hn'
      simp [hn'.not_gt]
    · have H : ∀ᶠ n in atTop, b < u n s := (tendsto_order.mp hs).1 b h
      simp only [if_pos h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [H] with n hn'
      simp [hn']
