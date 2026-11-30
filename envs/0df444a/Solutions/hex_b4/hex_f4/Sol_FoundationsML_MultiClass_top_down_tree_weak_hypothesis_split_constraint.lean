-- Prove2me | solution 1 for FoundationsML.MultiClass.top_down_tree_weak_hypothesis_split_constraint
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:01:44.06774+00:00
-- url     : https://prove2.me/submissions/97f59890-cfa6-41dc-80fc-4c3e4ca27ed2

import Mathlib

open MeasureTheory Set

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F H : Set Ω) (hF : MeasurableSet F) (hH : MeasurableSet H) (γ : ℝ) :
    let q : ℝ := μ.real F
    let τ : ℝ := μ.real H
    let r : ℝ := μ.real (F ∩ H) / τ
    let p : ℝ := μ.real (F ∩ Hᶜ) / (1 - τ)
    let δ : ℝ := r - p
    -- the balanced distribution: equal weight on positive and negative examples
    let P' : Measure Ω := ENNReal.ofReal (1 / (2 * q)) • μ.restrict F +
      ENNReal.ofReal (1 / (2 * (1 - q))) • μ.restrict Fᶜ
    0 < q → q < 1 → P'.real ((F ∩ Hᶜ) ∪ (Fᶜ ∩ H)) ≤ 1 / 2 - γ →
    (0 < τ → τ < 1 → q = (1 - τ) * p + τ * r) ∧
    2 * γ * (q * (1 - q)) ≤ τ * (1 - τ) * δ ∧
    (0 ≤ γ → γ * (q * (1 - q)) ≤ τ * (1 - τ) * δ) := by
  intro q τ r p δ P' hq0 hq1 hbal
  set a := μ.real (F ∩ H) with ha
  set b := μ.real (Fᶜ ∩ H) with hb
  set c := μ.real (F ∩ Hᶜ) with hc
  set d := μ.real (Fᶜ ∩ Hᶜ) with hd
  have hq : q = a + c := by
    have := measureReal_inter_add_sdiff (μ := μ) (s := F) hH
    rw [sdiff_eq, ← ha, ← hc] at this
    simp only [q]; linarith
  have hτ : τ = a + b := by
    have := measureReal_inter_add_sdiff (μ := μ) (s := H) hF
    rw [sdiff_eq, inter_comm H F, inter_comm H Fᶜ, ← ha, ← hb] at this
    simp only [τ]; linarith
  have hq' : 1 - q = b + d := by
    have h1 := measureReal_add_measureReal_compl (μ := μ) hF
    rw [probReal_univ] at h1
    have h2 : μ.real Fᶜ = b + d := by
      have := measureReal_inter_add_sdiff (μ := μ) (s := Fᶜ) hH
      rw [sdiff_eq, ← hb, ← hd] at this
      linarith
    simp only [q]; linarith
  have a0 : 0 ≤ a := measureReal_nonneg
  have b0 : 0 ≤ b := measureReal_nonneg
  have c0 : 0 ≤ c := measureReal_nonneg
  have d0 : 0 ≤ d := measureReal_nonneg
  -- the balanced error
  have hE : P'.real ((F ∩ Hᶜ) ∪ (Fᶜ ∩ H)) = c / (2 * q) + b / (2 * (1 - q)) := by
    have hs : MeasurableSet ((F ∩ Hᶜ) ∪ (Fᶜ ∩ H)) :=
      (hF.inter hH.compl).union (hF.compl.inter hH)
    have e1 : ((F ∩ Hᶜ) ∪ (Fᶜ ∩ H)) ∩ F = F ∩ Hᶜ := by
      ext ω; simp only [mem_inter_iff, mem_union, mem_compl_iff]; tauto
    have e2 : ((F ∩ Hᶜ) ∪ (Fᶜ ∩ H)) ∩ Fᶜ = Fᶜ ∩ H := by
      ext ω; simp only [mem_inter_iff, mem_union, mem_compl_iff]; tauto
    simp only [P', measureReal_def, Measure.add_apply, Measure.smul_apply,
      Measure.restrict_apply hs, e1, e2, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by have : 0 < 1 - q := by linarith
                                positivity)]
    simp only [hc, hb, measureReal_def]
    ring
  -- the key identity  τ(1-τ)δ = ad - bc
  have hkey : τ * (1 - τ) * δ = a * d - b * c := by
    have hτ' : 1 - τ = c + d := by linarith
    have aτ : a ≤ τ := by linarith
    have cτ : c ≤ 1 - τ := by linarith
    simp only [δ, r, p]
    try rw [← ha]
    try rw [← hc]
    rcases eq_or_lt_of_le (show 0 ≤ τ by linarith) with h0 | h0
    · have : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [← h0, this, hb0]; ring
    rcases eq_or_lt_of_le (show 0 ≤ 1 - τ by linarith) with h1 | h1
    · have : c = 0 := by linarith
      have hd0 : d = 0 := by linarith
      rw [← h1, this, hd0]; ring
    field_simp
    rw [hτ'] at *; rw [hτ]; ring
  -- the balanced error formula gives  ad - bc = 2 q (1-q) (1/2 - E)
  have hid : a * d - b * c = 2 * (q * (1 - q)) * (1 / 2 - (c / (2 * q) + b / (2 * (1 - q)))) := by
    have h1 : 0 < 1 - q := by linarith
    rw [hq', hq]
    rw [hq'] at h1
    rw [hq] at hq0
    field_simp
    ring
  have hmain : 2 * γ * (q * (1 - q)) ≤ τ * (1 - τ) * δ := by
    rw [hkey, hid, ← hE]
    have : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
    nlinarith
  refine ⟨fun h0 h1 => ?_, hmain, fun hγ => ?_⟩
  · have hτ' : 1 - τ ≠ 0 := by linarith
    show q = (1 - τ) * (c / (1 - τ)) + τ * (a / τ)
    rw [mul_div_cancel₀ _ hτ', mul_div_cancel₀ _ (ne_of_gt h0), hq]; ring
  · have : 0 ≤ γ * (q * (1 - q)) := mul_nonneg hγ (mul_nonneg hq0.le (by linarith))
    linarith
