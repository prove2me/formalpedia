-- Prove2me | solution 1 for AvramDividend.Classical.avram_a24_original_clipped_gaussian_active_mask_stoppingSigma
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:46:40.714172+00:00
-- url     : https://prove2.me/submissions/a5d9621d-d050-4ae0-9800-a0993eea9a6b

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (σ τ : Ω → ℝ≥0)
    (hσstop : IsStoppingTime 𝓕.rightCont
      (fun ω => (σ ω : WithTop ℝ≥0)))
    (s : ℝ≥0) (hτ : ∀ ω, τ ω = min s (σ ω))
    (hτstop : IsStoppingTime 𝓕.rightCont
      (fun ω => (τ ω : WithTop ℝ≥0))) :
    MeasurableSet[hτstop.measurableSpace] {ω : Ω | s < σ ω} := by
  have hset : {ω : Ω | s < σ ω} = {ω | ((σ ω : ℝ≥0) : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)}ᶜ := by
    ext ω; simp only [mem_setOf_eq, mem_compl_iff]; rw [WithTop.coe_le_coe, not_le]
  have hs : MeasurableSet[𝓕.rightCont s] {ω : Ω | s < σ ω} := by
    rw [hset]; exact (hσstop s).compl
  refine ⟨?_, fun i => ?_⟩
  · exact (le_iSup (fun t => 𝓕.rightCont t) s) _ hs
  · by_cases hsi : s ≤ i
    · have : {ω : Ω | s < σ ω} ∩ {ω | ((τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)} =
          {ω : Ω | s < σ ω} := by
        ext ω
        simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
        intro _
        rw [WithTop.coe_le_coe, hτ ω]
        exact (min_le_left _ _).trans hsi
      rw [this]
      exact 𝓕.rightCont.mono hsi _ hs
    · push_neg at hsi
      have : {ω : Ω | s < σ ω} ∩ {ω | ((τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)} = ∅ := by
        ext ω
        simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        rw [WithTop.coe_le_coe, hτ ω] at h2
        rcases min_le_iff.mp h2 with h | h
        · exact absurd (h.trans_lt hsi) (lt_irrefl _)
        · exact absurd (h1.trans_le (h.trans hsi.le)) (lt_irrefl _)
      rw [this]
      exact @MeasurableSet.empty _ (𝓕.rightCont i)
