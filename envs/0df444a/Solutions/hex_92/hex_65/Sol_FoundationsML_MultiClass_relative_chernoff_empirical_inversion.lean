-- Prove2me | solution 1 for FoundationsML.MultiClass.relative_chernoff_empirical_inversion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:00:28.232615+00:00
-- url     : https://prove2.me/submissions/10b26396-a30d-4fa9-bbd4-9bbb2ff1726f

import Mathlib

theorem solution (p ph L m : ℝ) (hm : 0 < m) (hp : 0 ≤ p) (hph : 0 ≤ ph) (hL : 0 ≤ L)
    (h : p - ph ≤ Real.sqrt (2 * p * L / m)) :
    -- the root of the quadratic `m p² - (2 m p̂ + 2 L) p + m p̂² ≤ 0`
    p ≤ ph + L / m + Real.sqrt (2 * ph * L / m + L ^ 2 / m ^ 2) ∧
    -- Lemma 6
    p ≤ ph + Real.sqrt (2 * ph * L / m) + 2 * L / m ∧
    -- Corollary 7: with `p̂ = k / m` and `k > 0`
    (∀ k : ℝ, 0 < k → ph = k / m →
      p - ph ≤ ph * (Real.sqrt (2 * L / k) + 2 * L / k)) := by
  have hLm : 0 ≤ L / m := div_nonneg hL hm.le
  have h1 : p ≤ ph + L / m + Real.sqrt (2 * ph * L / m + L ^ 2 / m ^ 2) := by
    by_cases hle : p ≤ ph
    · have := Real.sqrt_nonneg (2 * ph * L / m + L ^ 2 / m ^ 2); linarith
    push Not at hle
    have hsq : (p - ph) ^ 2 ≤ 2 * p * L / m := by
      have h0 : 0 ≤ p - ph := by linarith
      have := pow_le_pow_left₀ h0 h 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have key : (p - (ph + L / m)) ^ 2 ≤ 2 * ph * L / m + L ^ 2 / m ^ 2 := by
      have e1 : (p - (ph + L / m)) ^ 2 = (p - ph) ^ 2 - 2 * p * L / m + 2 * ph * L / m +
          L ^ 2 / m ^ 2 := by field_simp; ring
      rw [e1]; linarith
    have := Real.abs_le_sqrt key
    have := le_abs_self (p - (ph + L / m))
    linarith
  have h2 : p ≤ ph + Real.sqrt (2 * ph * L / m) + 2 * L / m := by
    have hs : Real.sqrt (2 * ph * L / m + L ^ 2 / m ^ 2) ≤ Real.sqrt (2 * ph * L / m) + L / m := by
      rw [Real.sqrt_le_left (by positivity)]
      have := Real.sq_sqrt (show 0 ≤ 2 * ph * L / m by positivity)
      have := Real.sqrt_nonneg (2 * ph * L / m)
      have e : L ^ 2 / m ^ 2 = (L / m) ^ 2 := by rw [div_pow]
      rw [e]
      nlinarith [mul_nonneg this hLm]
    have : 2 * L / m = L / m + L / m := by ring
    linarith
  refine ⟨h1, h2, fun k hk hph' => ?_⟩
  have hs : Real.sqrt (2 * ph * L / m) = ph * Real.sqrt (2 * L / k) := by
    have e : 2 * ph * L / m = ph ^ 2 * (2 * L / k) := by
      rw [hph']; field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hph]
  have hl : 2 * L / m = ph * (2 * L / k) := by
    rw [hph']; field_simp
  rw [mul_add, ← hs, ← hl]
  linarith
