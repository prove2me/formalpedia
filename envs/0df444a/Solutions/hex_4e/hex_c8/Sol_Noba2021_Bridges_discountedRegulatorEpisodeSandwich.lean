-- Prove2me | solution 1 for Noba2021.Bridges.discountedRegulatorEpisodeSandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:47:34.535473+00:00
-- url     : https://prove2.me/submissions/5449c2e7-91a9-4511-b55f-0c1a22907be6

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) (ε : ℝ≥0∞)
    (A B : ℕ → Set ℝ) (u l : ℕ → ℝ≥0∞)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hC : μ (⋃ i, A i)ᶜ = 0) (hDisj : Pairwise (Disjoint on B))
    (hAm : ∀ i, μ (A i) ≤ ε) (hBm : ∀ i, ε ≤ μ (B i))
    (hU : ∀ i t, t ∈ A i → f t ≤ u i)
    (hL : ∀ i t, t ∈ B i → l i ≤ f t) :
    ε*(∑' i, l i) ≤ (∫⁻ t, f t ∂μ) ∧
      (∫⁻ t, f t ∂μ) ≤ ε*(∑' i, u i) := by
  constructor
  · rw [← ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' i, ∫⁻ t in B i, f t ∂μ := by
        apply ENNReal.tsum_le_tsum
        intro i
        calc
          ε*l i ≤ μ (B i)*l i := by gcongr; exact hBm i
          _ = ∫⁻ _ in B i, l i ∂μ := by
            rw [lintegral_const,Measure.restrict_apply_univ,mul_comm]
          _ ≤ _ := lintegral_mono_ae (by
            filter_upwards [ae_restrict_mem (hB i)] with t ht
            exact hL i t ht)
      _ = ∫⁻ t in ⋃ i, B i, f t ∂μ := (lintegral_iUnion hB hDisj f).symm
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  · have hμ : μ.restrict (⋃ i, A i) = μ := by
      exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hC)
    rw [← ENNReal.tsum_mul_left]
    calc
      _ = ∫⁻ t in ⋃ i, A i, f t ∂μ := by rw [hμ]
      _ ≤ ∑' i, ∫⁻ t in A i, f t ∂μ := lintegral_iUnion_le A f
      _ ≤ _ := by
        apply ENNReal.tsum_le_tsum
        intro i
        calc
          _ ≤ ∫⁻ _ in A i, u i ∂μ := lintegral_mono_ae (by
            filter_upwards [ae_restrict_mem (hA i)] with t ht
            exact hU i t ht)
          _ = μ (A i)*u i := by
            rw [lintegral_const,Measure.restrict_apply_univ,mul_comm]
          _ ≤ ε*u i := by gcongr; exact hAm i
