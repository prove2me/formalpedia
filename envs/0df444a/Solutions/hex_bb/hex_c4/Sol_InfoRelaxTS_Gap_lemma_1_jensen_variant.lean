-- Prove2me | solution 1 for InfoRelaxTS.Gap.lemma_1_jensen_variant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:08:28.754753+00:00
-- url     : https://prove2.me/submissions/5c44f35e-b779-4ae7-ba49-dbc5f73fa80c

import Mathlib

open MeasureTheory

namespace InfoRelaxTS.Gap.L1

/-- Pointwise inequality (129). -/
theorem pointwise (φ : ℝ → ℝ) (hφ : Monotone φ) (μ x : ℝ) :
    max (μ + φ x) 0 + (x - μ) * (if 0 ≤ μ + φ μ then 1 else 0) ≤ max (x + φ x) 0 := by
  split_ifs with h
  · rw [mul_one]
    rcases le_total μ x with hx | hx
    · have := hφ hx
      rw [max_eq_left (by linarith)]
      exact le_trans (by linarith) (le_max_left _ _)
    · rcases le_total 0 (μ + φ x) with h2 | h2
      · rw [max_eq_left h2]; exact le_trans (by linarith) (le_max_left _ _)
      · rw [max_eq_right h2]; exact le_trans (by linarith) (le_max_right _ _)
  · rw [mul_zero, add_zero]
    rcases le_total μ x with hx | hx
    · exact max_le_max (by linarith) le_rfl
    · have := hφ hx
      rw [max_eq_right (by push Not at h; linarith)]
      exact le_max_right _ _

theorem main {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (φ : ℝ → ℝ) (hφ : Monotone φ)
    (hX : Integrable X P) (hint : Integrable (fun ω => max (X ω + φ (X ω)) 0) P) :
    ∫ ω, max ((∫ ω', X ω' ∂P) + φ (X ω)) 0 ∂P ≤ ∫ ω, max (X ω + φ (X ω)) 0 ∂P := by
  set μ := ∫ ω', X ω' ∂P with hμ
  set I : ℝ := if 0 ≤ μ + φ μ then 1 else 0 with hI
  have hmeas : AEStronglyMeasurable (fun ω => max (μ + φ (X ω)) 0) P := by
    have h1 : Measurable φ := hφ.measurable
    exact ((h1.comp_aemeasurable hX.aemeasurable).const_add μ).max
      aemeasurable_const |>.aestronglyMeasurable
  have hint2 : Integrable (fun ω => max (μ + φ (X ω)) 0) P := by
    refine Integrable.mono' (hint.add (hX.sub (integrable_const μ)).abs) hmeas
      (Filter.Eventually.of_forall fun ω => ?_)
    have h0 : 0 ≤ max (μ + φ (X ω)) 0 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    simp only [Pi.add_apply, Pi.sub_apply]
    have h3 : max (μ + φ (X ω)) 0 ≤ max (X ω + φ (X ω)) 0 + |X ω - μ| := by
      rcases le_total 0 (μ + φ (X ω)) with h | h
      · rw [max_eq_left h]
        have := le_abs_self (μ - X ω)
        rw [abs_sub_comm] at this
        have h4 := le_max_left (X ω + φ (X ω)) 0
        linarith
      · rw [max_eq_right h]; positivity
    exact h3
  have hlin : Integrable (fun ω => (X ω - μ) * I) P :=
    (hX.sub (integrable_const μ)).mul_const I
  calc ∫ ω, max (μ + φ (X ω)) 0 ∂P
      = ∫ ω, (max (μ + φ (X ω)) 0 + (X ω - μ) * I) ∂P := by
        rw [integral_add hint2 hlin, integral_mul_const, integral_sub hX (integrable_const μ),
          integral_const, probReal_univ, one_smul, ← hμ, sub_self, zero_mul, add_zero]
    _ ≤ ∫ ω, max (X ω + φ (X ω)) 0 ∂P :=
        integral_mono (hint2.add hlin) hint fun ω => pointwise φ hφ μ (X ω)

end InfoRelaxTS.Gap.L1

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (φ : ℝ → ℝ) (hφ : Monotone φ)
    (hX : Integrable X P) (hint : Integrable (fun ω => max (X ω + φ (X ω)) 0) P) :
    ∫ ω, max ((∫ ω', X ω' ∂P) + φ (X ω)) 0 ∂P ≤ ∫ ω, max (X ω + φ (X ω)) 0 ∂P :=
  InfoRelaxTS.Gap.L1.main P X φ hφ hX hint
