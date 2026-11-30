-- Prove2me | solution 1 for RH.Transport.RetunedHeight.uniform_height_after_degree
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T17:39:48.07371+00:00
-- url     : https://prove2.me/submissions/b5cba127-5609-4325-82ed-4e1d65edd5c5

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter

theorem solution {I : Type*} (moment : I → ℝ → ℝ → ℝ → Prop)
    (t cost eps : ℝ)
    (height_choice : ∀ J : ℝ, 0 ≤ J → ∃ τ : ℝ,
      0 < τ ∧ τ < (1 / 200 : ℝ) / 2 ∧ 4 * τ < (1 / 200 : ℝ) * cost ∧
      τ < t ∧ 2 * τ * (1 + J) ≤ t ∧ τ * (2 + 4 * eps) < t)
    (mono : ∀ i Z τ C D, 1 < Z → C ≤ D → moment i Z τ C → moment i Z τ D)
    (arithmetic : ∃ J : ℕ, ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop,
      1 < Z ∧ ∀ τ : ℝ, 0 ≤ τ → moment i Z τ (C * (1 + Z ^ (2 * τ)) ^ J)) :
    ∃ τ : ℝ, 0 < τ ∧ τ < (1 / 200 : ℝ) / 2 ∧ 4 * τ < (1 / 200 : ℝ) * cost ∧
      τ < t ∧ 2 * τ ≤ t ∧ τ * (2 + 4 * eps) < t ∧
      ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, 1 < Z ∧ moment i Z τ (C * Z ^ t) := by
  obtain ⟨J, hmoment⟩ := arithmetic
  obtain ⟨τ, hτ, hd, hc, ht, hJ, heps⟩ := height_choice J (Nat.cast_nonneg J)
  have hτJ : 0 ≤ 2 * τ * (J : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg J)
  have hτ2 : 2 * τ ≤ t := by linarith
  have hpow : 2 * τ * (J : ℝ) ≤ t := by linarith
  refine ⟨τ, hτ, hd, hc, ht, hτ2, heps, ?_⟩
  intro i
  obtain ⟨C, hC, hb⟩ := hmoment i
  refine ⟨C * (2 : ℝ) ^ J, by positivity, ?_⟩
  filter_upwards [hb] with Z hZ
  obtain ⟨hZ, hall⟩ := hZ
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ.le
  have hscale : 1 ≤ Z ^ (2 * τ) := Real.one_le_rpow hZ.le (by linarith)
  refine ⟨hZ, mono i Z τ _ _ hZ ?_ (hall τ hτ.le)⟩
  calc
    C * (1 + Z ^ (2 * τ)) ^ J ≤ C * (2 * Z ^ (2 * τ)) ^ J := by
      gcongr
      linarith
    _ = (C * (2 : ℝ) ^ J) * Z ^ (2 * τ * (J : ℝ)) := by
      rw [mul_pow, Real.rpow_mul_natCast hZ0 (2 * τ) J]
      ring
    _ ≤ (C * (2 : ℝ) ^ J) * Z ^ t := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ.le hpow)
        (by positivity)
