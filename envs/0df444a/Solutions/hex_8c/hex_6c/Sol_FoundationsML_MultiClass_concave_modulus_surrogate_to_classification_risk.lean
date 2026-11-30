-- Prove2me | solution 1 for FoundationsML.MultiClass.concave_modulus_surrogate_to_classification_risk
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:18:11.310738+00:00
-- url     : https://prove2.me/submissions/89e48f20-b066-4bf1-a0f0-2c505c02c670

import Mathlib
import Theorems.hex_46.hex_a4.Thm_FoundationsML_MultiClass_weighted_jensen_surrogate_regret_transfer

open MeasureTheory Filter Topology

theorem solution (ζ : ℝ → ℝ) (hconv : ConvexOn ℝ (Set.Ici 0) ζ) (hζ0 : ζ 0 ≤ 0)
    (hζpos : ∀ ε, 0 < ε → 0 < ζ ε) (M : ℝ) (hM : 0 ≤ M) :
    let ξ : ℝ → ℝ := fun δ => sSup {ε | 0 ≤ ε ∧ ε ≤ M ∧ ζ ε ≤ δ}
    ConcaveOn ℝ (Set.Ici 0) ξ ∧ ξ 0 = 0 ∧ Tendsto ξ (𝓝[≥] 0) (𝓝 0) ∧
    ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (e v D : X → ℝ),
      (∀ x, 0 ≤ e x) → (∀ x, 0 < v x) → (∀ x, e x ≤ M * v x) → ∫ x, v x ∂μ = 1 →
      Integrable e μ → Integrable v μ → Integrable D μ →
      Integrable (fun x => v x * ζ (e x / v x)) μ →
      (∀ x, v x * ζ (e x / v x) ≤ D x) →
      ∫ x, e x ∂μ ≤ ξ (∫ x, D x ∂μ) := by
  intro ξ
  set S : ℝ → Set ℝ := fun δ => {ε | 0 ≤ ε ∧ ε ≤ M ∧ ζ ε ≤ δ}
  have hbdd : ∀ δ, BddAbove (S δ) := fun δ => ⟨M, fun ε hε => hε.2.1⟩
  have hne : ∀ δ, 0 ≤ δ → (S δ).Nonempty := fun δ hδ => ⟨0, le_rfl, hM, hζ0.trans hδ⟩
  have hmem : ∀ δ ε, ε ∈ S δ → ε ≤ ξ δ := fun δ ε h => le_csSup (hbdd δ) h
  have hξ0 : ∀ δ, 0 ≤ δ → 0 ≤ ξ δ := fun δ hδ => hmem δ 0 ⟨le_rfl, hM, hζ0.trans hδ⟩
  -- beyond η, ζ ≥ ζ η
  have hgrow : ∀ η ε, 0 < η → η ≤ ε → ζ η ≤ ζ ε := by
    intro η ε hη hηε
    rcases hηε.lt_or_eq with h | h
    · have := hconv.slope_mono_adjacent (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith)) hη h
      have h1 : 0 ≤ (ζ η - ζ 0) / (η - 0) := div_nonneg (by linarith [hζpos η hη]) (by linarith)
      have h2 : 0 ≤ (ζ ε - ζ η) / (ε - η) := h1.trans this
      have := (div_nonneg_iff.1 h2)
      rcases this with ⟨h3, _⟩ | ⟨_, h4⟩
      · linarith
      · linarith
    · rw [h]
  refine ⟨⟨convex_Ici 0, fun δ1 hδ1 δ2 hδ2 a b ha hb hab => ?_⟩, ?_, ?_, ?_⟩
  · -- concavity
    simp only [smul_eq_mul]
    have hδ : 0 ≤ a * δ1 + b * δ2 := by
      have := Set.mem_Ici.1 hδ1; have := Set.mem_Ici.1 hδ2; positivity
    have key : ∀ ε1 ∈ S δ1, ∀ ε2 ∈ S δ2, a * ε1 + b * ε2 ≤ ξ (a * δ1 + b * δ2) := by
      intro ε1 h1 ε2 h2
      apply hmem
      refine ⟨by nlinarith [h1.1, h2.1], ?_, ?_⟩
      · nlinarith [h1.2.1, h2.2.1]
      · have hc := hconv.2 (Set.mem_Ici.2 h1.1) (Set.mem_Ici.2 h2.1) ha hb hab
        simp only [smul_eq_mul] at hc
        nlinarith [h1.2.2, h2.2.2]
    rcases ha.eq_or_lt with ha0 | hapos
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_mul, zero_add, one_mul]; exact le_rfl
    rcases hb.eq_or_lt with hb0 | hbpos
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      simp only [zero_mul, add_zero, one_mul]; exact le_rfl
    have step1 : ∀ ε2 ∈ S δ2, a * ξ δ1 + b * ε2 ≤ ξ (a * δ1 + b * δ2) := by
      intro ε2 h2
      have : ξ δ1 ≤ (ξ (a * δ1 + b * δ2) - b * ε2) / a := by
        refine csSup_le (hne δ1 hδ1) fun ε1 h1 => ?_
        rw [le_div_iff₀ hapos]; linarith [key ε1 h1 ε2 h2]
      rw [le_div_iff₀ hapos] at this; linarith
    have : ξ δ2 ≤ (ξ (a * δ1 + b * δ2) - a * ξ δ1) / b := by
      refine csSup_le (hne δ2 hδ2) fun ε2 h2 => ?_
      rw [le_div_iff₀ hbpos]; linarith [step1 ε2 h2]
    rw [le_div_iff₀ hbpos] at this; linarith
  · -- ξ 0 = 0
    refine le_antisymm (csSup_le (hne 0 le_rfl) fun ε hε => ?_) (hξ0 0 le_rfl)
    by_contra h; push Not at h
    linarith [hζpos ε h, hε.2.2]
  · -- continuity at 0 from the right
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    refine ⟨ζ (η / 2), hζpos _ (by linarith), fun δ hδ hdist => ?_⟩
    have hδ0 : 0 ≤ δ := hδ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ0] at hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hξ0 δ hδ0)]
    have : ξ δ ≤ η / 2 := by
      refine csSup_le (hne δ hδ0) fun ε hε => ?_
      by_contra h; push Not at h
      have := hgrow (η / 2) ε (by linarith) h.le
      linarith [hε.2.2]
    linarith
  · intro X _ μ _ e v D he0 hv heM hv1 hei hvi hDi hζi hpt
    have hj := FoundationsML.MultiClass.weighted_jensen_surrogate_regret_transfer μ e v D ζ he0 hv hv1
      hei hvi hDi hζi hconv hpt
    apply hmem
    refine ⟨integral_nonneg he0, ?_, hj⟩
    calc ∫ x, e x ∂μ ≤ ∫ x, M * v x ∂μ := integral_mono hei (hvi.const_mul M) heM
      _ = M := by rw [integral_const_mul, hv1, mul_one]
