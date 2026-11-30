-- Prove2me | solution 1 for MetricTSPSublinear.overview_cover_characterization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:18:10.755194+00:00
-- url     : https://prove2.me/submissions/c8b80b94-a8f3-423a-877e-f661b1b7742c

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem solution (hu hv au av : ℕ) (hau : au ≤ hu) (hav : av ≤ hv) (D : ℝ) :
    ((au : ℝ) + av ≤ D) ↔
      ((∀ i j : ℕ, 1 ≤ i → i ≤ hu → 1 ≤ j → j ≤ hv → D < (i : ℝ) + j → au < i ∨ av < j) ∧
        (au : ℝ) ≤ D ∧ (av : ℝ) ≤ D) := by
  have hau0 : (0 : ℝ) ≤ au := Nat.cast_nonneg _
  have hav0 : (0 : ℝ) ≤ av := Nat.cast_nonneg _
  constructor
  · intro h
    refine ⟨fun i j _ _ _ _ hD => ?_, by linarith, by linarith⟩
    by_contra hc
    push Not at hc
    have h1 : (i : ℝ) ≤ au := by exact_mod_cast hc.1
    have h2 : (j : ℝ) ≤ av := by exact_mod_cast hc.2
    linarith
  · rintro ⟨hcov, hu', hv'⟩
    rcases Nat.eq_zero_or_pos au with h0 | h0
    · rw [h0]; simpa using hv'
    rcases Nat.eq_zero_or_pos av with h1 | h1
    · rw [h1]; simpa using hu'
    by_contra hlt
    push Not at hlt
    rcases hcov au av h0 hau h1 hav hlt with h | h <;> exact lt_irrefl _ h
