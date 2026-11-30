-- Prove2me | solution 1 for FoundationsML.MultiClass.isc_implies_uniform_classification_consistency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:18:14.320647+00:00
-- url     : https://prove2.me/submissions/24348223-b7bf-41e3-9746-2bec10855168

import Mathlib
import Theorems.hex_9b.hex_b2.Thm_FoundationsML_MultiClass_isc_uniform_calibration_gap

open Finset MeasureTheory

theorem solution {K : ℕ} (hK : 0 < K) (Ψ : Fin K → (Fin K → ℝ) → ℝ) (Ω : Set (Fin K → ℝ))
    (hΩ : Ω.Nonempty) (B : ℝ) (hB : ∀ c, ∀ f ∈ Ω, B ≤ Ψ c f) (a : Fin K → ℝ)
    (hISC : ∀ q : Fin K → ℝ, (∀ c, 0 ≤ q c) → ∑ c, q c = 1 → ∀ c, (∃ k, a c * q c < a k * q k) →
      sInf ((fun f => ∑ k, q k * Ψ k f) '' Ω) <
        sInf ((fun f => ∑ k, q k * Ψ k f) '' {f | f ∈ Ω ∧ ∀ k, f k ≤ f c})) :
    ∀ ε₁ > 0, ∃ ε₂ > 0, ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (η : X → Fin K → ℝ) (f : X → Fin K → ℝ) (T : (Fin K → ℝ) → Fin K),
      (∀ x c, 0 ≤ η x c) → (∀ x, ∑ c, η x c = 1) → (∀ x, f x ∈ Ω) →
      (∀ (g : Fin K → ℝ) (k : Fin K), g k ≤ g (T g)) →
      Integrable (fun x => ∑ k, η x k * Ψ k (f x) - sInf ((fun g => ∑ k, η x k * Ψ k g) '' Ω)) μ →
      ∫ x, (∑ k, η x k * Ψ k (f x) - sInf ((fun g => ∑ k, η x k * Ψ k g) '' Ω)) ∂μ ≤ ε₂ →
      ∫ x, (univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (fun k => a k * η x k) -
        a (T (f x)) * η x (T (f x))) ∂μ ≤ ε₁ := by
  intro ε₁ hε₁
  obtain ⟨δ, hδ, hgap⟩ := FoundationsML.MultiClass.isc_uniform_calibration_gap Ψ Ω hΩ B hB a hISC
    (ε₁ / 2) (by linarith)
  set A := 2 * ∑ k, |a k| + 1
  have hA : 0 < A := by positivity
  refine ⟨δ * ε₁ / (2 * A), by positivity, ?_⟩
  intro X _ μ _ η f T hη0 hη1 hfΩ hT hDi hDle
  set hne := univ_nonempty_iff.2 (⟨⟨0, hK⟩⟩ : Nonempty (Fin K))
  set e : X → ℝ := fun x => univ.sup' hne (fun k => a k * η x k) - a (T (f x)) * η x (T (f x))
  set D : X → ℝ := fun x => ∑ k, η x k * Ψ k (f x) - sInf ((fun g => ∑ k, η x k * Ψ k g) '' Ω)
  have hD0 : ∀ x, 0 ≤ D x := by
    intro x
    have hbdd : BddBelow ((fun g => ∑ k, η x k * Ψ k g) '' Ω) := ⟨B, by
      rintro _ ⟨g, hg, rfl⟩
      have h1 : ∑ k, η x k * B ≤ ∑ k, η x k * Ψ k g :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB k g hg) (hη0 x k)
      rw [← sum_mul, hη1 x, one_mul] at h1; exact h1⟩
    have := csInf_le hbdd ⟨f x, hfΩ x, rfl⟩
    simp only [D]; linarith
  have he0 : ∀ x, 0 ≤ e x := by
    intro x; simp only [e]
    have := le_sup' (fun k => a k * η x k) (mem_univ (T (f x)))
    linarith
  have hηle : ∀ x k, η x k ≤ 1 := by
    intro x k
    have := single_le_sum (f := η x) (fun j _ => hη0 x j) (mem_univ k); linarith [hη1 x]
  have habs : ∀ x k, |a k| * η x k ≤ ∑ j, |a j| := by
    intro x k
    calc |a k| * η x k ≤ |a k| * 1 := mul_le_mul_of_nonneg_left (hηle x k) (abs_nonneg _)
      _ = |a k| := mul_one _
      _ ≤ ∑ j, |a j| := single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (mem_univ k)
  have heA : ∀ x, e x ≤ A := by
    intro x; simp only [e]
    have h1 : univ.sup' hne (fun k => a k * η x k) ≤ ∑ k, |a k| := by
      refine sup'_le _ _ fun k _ => ?_
      calc a k * η x k ≤ |a k| * η x k := mul_le_mul_of_nonneg_right (le_abs_self _) (hη0 x k)
        _ ≤ ∑ j, |a j| := habs x k
    have h4 : -(a (T (f x)) * η x (T (f x))) ≤ |a (T (f x))| * η x (T (f x)) := by
      have := neg_abs_le (a (T (f x)))
      nlinarith [hη0 x (T (f x))]
    linarith [habs x (T (f x))]
  -- pointwise linear bound
  have hpt : ∀ x, e x ≤ ε₁ / 2 + (A / δ) * D x := by
    intro x
    by_cases hex : e x < ε₁ / 2
    · have : 0 ≤ (A / δ) * D x := mul_nonneg (div_nonneg hA.le hδ.le) (hD0 x)
      linarith
    · push Not at hex
      obtain ⟨k, -, hk⟩ := exists_max_image univ (fun k => a k * η x k) hne
      have hsup : univ.sup' hne (fun k => a k * η x k) = a k * η x k :=
        le_antisymm (sup'_le _ _ fun j _ => hk j (mem_univ j)) (le_sup' (fun k => a k * η x k) (mem_univ k))
      have hcond : ∃ k', a (T (f x)) * η x (T (f x)) + ε₁ / 2 ≤ a k' * η x k' := by
        refine ⟨k, ?_⟩; simp only [e, hsup] at hex; linarith
      have hg := hgap (η x) (hη0 x) (hη1 x) (T (f x)) hcond (f x) (hfΩ x) (hT (f x))
      have hDδ : δ ≤ D x := by simp only [D]; linarith
      have : A ≤ (A / δ) * D x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith
      linarith [heA x]
  have hint : Integrable (fun x => ε₁ / 2 + (A / δ) * D x) μ :=
    (integrable_const _).add (hDi.const_mul _)
  calc ∫ x, e x ∂μ ≤ ∫ x, (ε₁ / 2 + (A / δ) * D x) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall he0) hint (Filter.Eventually.of_forall hpt)
    _ = ε₁ / 2 + (A / δ) * ∫ x, D x ∂μ := by
        rw [integral_add (integrable_const _) (hDi.const_mul _), integral_const_mul, integral_const,
          probReal_univ, one_smul]
    _ ≤ ε₁ / 2 + (A / δ) * (δ * ε₁ / (2 * A)) := by
        gcongr
    _ = ε₁ := by field_simp; ring
