-- Prove2me | solution 1 for RefractedLevy2010.Bridges.rationalEntranceFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:10:29.468855+00:00
-- url     : https://prove2.me/submissions/9ff946f0-980c-4bcd-8d85-e926af4fa2f9

import Mathlib

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution (A : Set ℝ) (hA : IsOpen A) :
    let T : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p =>
      ⨅ r : ℚ, if p.1 + p.2 ((r : ℝ).toNNReal) ∈ A then
        (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤
    Measurable T ∧
      ∀ x : ℝ, ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        T (x,f) = ⨅ t : ℝ≥0, ⨅ (_ : x+f t ∈ A), (t : ℝ≥0∞) := by
  classical
  let T : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p =>
    ⨅ r : ℚ, if p.1 + p.2 ((r : ℝ).toNNReal) ∈ A then
      (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤
  refine ⟨Measurable.iInf (fun r =>
    measurable_const.ite (hA.measurableSet.preimage
      (measurable_fst.add ((measurable_pi_apply _).comp measurable_snd))) measurable_const),?_⟩
  intro x f hf
  let C := ⨅ t : ℝ≥0, ⨅ (_ : x+f t ∈ A), (t : ℝ≥0∞)
  refine le_antisymm ?_ ?_
  · apply le_iInf₂
    intro t ht
    by_contra! H
    have hRight : ContinuousWithinAt (fun s => x+f s) (Ici t) t :=
      continuousWithinAt_const.add (hf t)
    obtain ⟨u,hu,hI⟩ := (nhdsGE_basis t).mem_iff.mp (hRight.tendsto (hA.mem_nhds ht))
    have htmin : (t : ℝ≥0∞) < min (T (x,f)) (u : ℝ≥0∞) :=
      lt_min H (ENNReal.coe_lt_coe.mpr hu)
    obtain ⟨s,hs,hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp htmin
    obtain ⟨r,hr,hrs⟩ := exists_rat_btwn (show (t : ℝ) < (s : ℝ) from
      ENNReal.coe_lt_coe.mp hs)
    have hr0 : (0 : ℝ) ≤ r := t.coe_nonneg.trans hr.le
    have hrT : t ≤ (r : ℝ).toNNReal := by
      exact NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hr0]; exact hr.le)
    have hrS : (r : ℝ).toNNReal < s := by
      exact NNReal.coe_lt_coe.mp (by rwa [Real.coe_toNNReal _ hr0])
    have hrU : (r : ℝ).toNNReal < u := hrS.trans <|
      ENNReal.coe_lt_coe.mp (hs'.trans_le (min_le_right _ _))
    have hHit : x+f ((r : ℝ).toNNReal) ∈ A := hI ⟨hrT,hrU⟩
    have hLe : T (x,f) ≤ (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      dsimp only [T]
      simpa only [if_pos hHit] using (iInf_le (fun v : ℚ =>
        if x+f ((v : ℝ).toNNReal) ∈ A then
          (((v : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤) r)
    exact (ENNReal.coe_lt_coe.mpr hrS |>.trans (hs'.trans_le (min_le_left _ _))).not_ge hLe
  · apply le_iInf
    intro r
    by_cases hr : x + f ((r : ℝ).toNNReal) ∈ A
    · change C ≤ if x + f ((r : ℝ).toNNReal) ∈ A then _ else _
      rw [if_pos hr]
      exact (iInf_le _ _).trans (iInf_le _ hr)
    · change C ≤ if x + f ((r : ℝ).toNNReal) ∈ A then _ else _
      rw [if_neg hr]
      exact le_top
