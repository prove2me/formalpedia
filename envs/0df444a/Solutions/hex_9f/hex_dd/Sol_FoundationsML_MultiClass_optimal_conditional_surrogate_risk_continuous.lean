-- Prove2me | solution 1 for FoundationsML.MultiClass.optimal_conditional_surrogate_risk_continuous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:07:39.726404+00:00
-- url     : https://prove2.me/submissions/1f36c4d0-adcd-4eaa-a709-db3baed2154e

import Mathlib

open Finset

theorem solution {K : ℕ} (Ψ : Fin K → (Fin K → ℝ) → ℝ) (Ω : Set (Fin K → ℝ)) (hΩ : Ω.Nonempty)
    (B : ℝ) (hB : ∀ c, ∀ f ∈ Ω, B ≤ Ψ c f) :
    ContinuousOn (fun q : Fin K → ℝ => sInf ((fun f => ∑ c, q c * Ψ c f) '' Ω))
      {q | (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1} := by
  set Λ : Set (Fin K → ℝ) := {q | (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1}
  set Wf : (Fin K → ℝ) → (Fin K → ℝ) → ℝ := fun q f => ∑ c, q c * Ψ c f
  set Ws : (Fin K → ℝ) → ℝ := fun q => sInf ((Wf q) '' Ω)
  have hshift : ∀ q ∈ Λ, ∀ f, Wf q f - B = ∑ c, q c * (Ψ c f - B) := by
    intro q hq f
    simp only [Wf, mul_sub, sum_sub_distrib, ← sum_mul, hq.2, one_mul]
  have hlowf : ∀ q ∈ Λ, ∀ f ∈ Ω, B ≤ Wf q f := by
    intro q hq f hf
    have := hshift q hq f
    have : 0 ≤ ∑ c, q c * (Ψ c f - B) :=
      sum_nonneg fun c _ => mul_nonneg (hq.1 c) (by linarith [hB c f hf])
    linarith
  have hbdd : ∀ q ∈ Λ, BddBelow ((Wf q) '' Ω) := by
    intro q hq; exact ⟨B, by rintro _ ⟨f, hf, rfl⟩; exact hlowf q hq f hf⟩
  have hne : ∀ q, ((Wf q) '' Ω).Nonempty := fun q => hΩ.image _
  have hle : ∀ q ∈ Λ, ∀ f ∈ Ω, Ws q ≤ Wf q f :=
    fun q hq f hf => csInf_le (hbdd q hq) ⟨f, hf, rfl⟩
  have hgeB : ∀ q ∈ Λ, B ≤ Ws q := fun q hq =>
    le_csInf (hne q) (by rintro _ ⟨f, hf, rfl⟩; exact hlowf q hq f hf)
  -- domination lemma
  have hdom : ∀ q ∈ Λ, ∀ q' ∈ Λ, ∀ η : ℝ, 0 ≤ η → η ≤ 1 → (∀ c, (1 - η) * q c ≤ q' c) →
      B + (1 - η) * (Ws q - B) ≤ Ws q' := by
    intro q hq q' hq' η hη0 hη1 hqq
    refine le_csInf (hne q') ?_
    rintro _ ⟨f, hf, rfl⟩
    have h1 : (1 - η) * (Wf q f - B) ≤ Wf q' f - B := by
      rw [hshift q hq, hshift q' hq', mul_sum]
      refine sum_le_sum fun c _ => ?_
      have hp : 0 ≤ Ψ c f - B := by linarith [hB c f hf]
      calc (1 - η) * (q c * (Ψ c f - B)) = ((1 - η) * q c) * (Ψ c f - B) := by ring
        _ ≤ q' c * (Ψ c f - B) := mul_le_mul_of_nonneg_right (hqq c) hp
    have h2 : (1 - η) * (Ws q - B) ≤ (1 - η) * (Wf q f - B) :=
      mul_le_mul_of_nonneg_left (by linarith [hle q hq f hf]) (by linarith)
    show B + (1 - η) * (Ws q - B) ≤ Wf q' f
    linarith
  rw [Metric.continuousOn_iff]
  intro q hq ε hε
  -- minimum positive coordinate
  have hP : (univ.filter fun c => 0 < q c).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have : ∑ c, q c = 0 := sum_eq_zero fun c _ => le_antisymm (not_lt.1 (h (mem_univ c))) (hq.1 c)
    linarith [hq.2]
  obtain ⟨c0, hc0, hc0m⟩ := exists_min_image _ q hP
  set m0 := q c0
  have hm0 : 0 < m0 := (mem_filter.1 hc0).2
  have hm0le : ∀ c, 0 < q c → m0 ≤ q c := fun c hc => hc0m c (mem_filter.2 ⟨mem_univ c, hc⟩)
  set A := Ws q - B
  have hA : 0 ≤ A := by linarith [hgeB q hq]
  obtain ⟨_, ⟨f0, hf0, rfl⟩, hf0lt⟩ := exists_lt_of_csInf_lt (hne q)
    (show Ws q < Ws q + ε / 2 by linarith)
  set C := ∑ c, |Ψ c f0| + 1
  have hC : 0 < C := by positivity
  set δ := min (min m0 (m0 * ε / (2 * (A + 1)))) (ε / (4 * C))
  have hδ : 0 < δ := lt_min (lt_min hm0 (by positivity)) (by positivity)
  refine ⟨δ, hδ, fun q' hq' hd => ?_⟩
  have hcoord : ∀ c, |q' c - q c| < δ := fun c => by
    have := dist_le_pi_dist q' q c
    rw [Real.dist_eq] at this; linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · -- lower bound
    set η := δ / m0
    have hη0 : 0 ≤ η := div_nonneg hδ.le hm0.le
    have hη1 : η ≤ 1 := by
      rw [div_le_one hm0]; exact (min_le_left _ _).trans (min_le_left _ _)
    have hqq : ∀ c, (1 - η) * q c ≤ q' c := by
      intro c
      rcases (hq.1 c).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero]; exact hq'.1 c
      · have h1 := hcoord c
        rw [abs_lt] at h1
        have h2 : η * q c ≥ δ := by
          have := hm0le c hpos
          calc δ = η * m0 := by simp only [η]; field_simp
            _ ≤ η * q c := mul_le_mul_of_nonneg_left this hη0
        nlinarith
    have hd := hdom q hq q' hq' η hη0 hη1 hqq
    have hηA : η * A < ε := by
      have hδ2 : δ ≤ m0 * ε / (2 * (A + 1)) := (min_le_left _ _).trans (min_le_right _ _)
      have : η ≤ ε / (2 * (A + 1)) := by
        rw [div_le_iff₀ hm0]
        calc δ ≤ m0 * ε / (2 * (A + 1)) := hδ2
          _ = ε / (2 * (A + 1)) * m0 := by ring
      calc η * A ≤ ε / (2 * (A + 1)) * A := mul_le_mul_of_nonneg_right this hA
        _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    show -ε < Ws q' - Ws q
    nlinarith
  · -- upper bound
    have h1 : Ws q' ≤ Wf q' f0 := hle q' hq' f0 hf0
    have h2 : Wf q' f0 - Wf q f0 ≤ δ * C := by
      have : Wf q' f0 - Wf q f0 = ∑ c, (q' c - q c) * Ψ c f0 := by
        simp only [Wf, ← sum_sub_distrib, sub_mul]
      rw [this]
      calc ∑ c, (q' c - q c) * Ψ c f0 ≤ ∑ c, δ * |Ψ c f0| := by
            refine sum_le_sum fun c _ => ?_
            calc (q' c - q c) * Ψ c f0 ≤ |(q' c - q c) * Ψ c f0| := le_abs_self _
              _ = |q' c - q c| * |Ψ c f0| := abs_mul _ _
              _ ≤ δ * |Ψ c f0| := mul_le_mul_of_nonneg_right (hcoord c).le (abs_nonneg _)
        _ = δ * (C - 1) := by rw [← mul_sum]; simp only [C]; ring
        _ ≤ δ * C := by nlinarith
    have h3 : δ * C ≤ ε / 4 := by
      have : δ ≤ ε / (4 * C) := min_le_right _ _
      calc δ * C ≤ ε / (4 * C) * C := mul_le_mul_of_nonneg_right this hC.le
        _ = ε / 4 := by field_simp
    show Ws q' - Ws q < ε
    linarith
