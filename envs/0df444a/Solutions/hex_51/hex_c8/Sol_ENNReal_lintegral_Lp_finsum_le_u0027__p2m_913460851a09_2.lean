-- Prove2me | solution 2 for ENNReal.lintegral_Lp_finsum_le_u0027__p2m_913460851a09
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:09:18.247577+00:00
-- url     : https://prove2.me/submissions/7f32ce6f-937a-4b7f-93ed-be555ecd57f1

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic


open MeasureTheory ENNReal

open ENNReal

theorem _root_.solution {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    {ι : Type*} {f : ι → α → ENNReal} {I : Finset ι}
    (hf : ∀ i ∈ I, AEMeasurable (f i) μ) (hp : 1 ≤ p) :
    (∫⁻ (a : α), (∑ i ∈ I, f i a) ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ I, (∫⁻ (a : α), f i a ^ p ∂μ) ^ (1 / p)  := by
  classical
  have hp0 : (0:ℝ) < p := lt_of_lt_of_le one_pos hp
  induction I using Finset.induction with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)] <;> exact hp0
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, AEMeasurable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : AEMeasurable (fun a => ∑ i ∈ s, f i a) μ := Finset.aemeasurable_fun_sum s hs
    simp only [Finset.sum_insert hj]
    refine le_trans (ENNReal.lintegral_Lp_add_le (hf j (Finset.mem_insert_self _ _)) hsum hp) ?_
    exact add_le_add le_rfl (ih hs)


