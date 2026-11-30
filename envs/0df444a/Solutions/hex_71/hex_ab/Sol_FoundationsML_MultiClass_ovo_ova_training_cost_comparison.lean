-- Prove2me | solution 1 for FoundationsML.MultiClass.ovo_ova_training_cost_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:38:14.240356+00:00
-- url     : https://prove2.me/submissions/105d35c6-e8eb-4675-8a9d-5a9c68181d70

import Mathlib

open Filter

theorem solution :
    (∀ (k : ℕ), 2 ≤ k → ∀ (m α : ℝ), 0 ≤ m → 1 ≤ α →
      ((k : ℝ) * ((k : ℝ) - 1) / 2) * (2 * m / k) ^ α ≤ (k : ℝ) * m ^ α) ∧
    (∀ (m α : ℝ), 0 < m → 0 < α → α < 1 →
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        (k : ℝ) * m ^ α < ((k : ℝ) * ((k : ℝ) - 1) / 2) * (2 * m / k) ^ α) := by
  constructor
  · intro k hk m α hm hα
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < k := by linarith
    have h2k : 0 < 2 / (k : ℝ) := by positivity
    have h2k1 : 2 / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; exact hk'
    rw [show 2 * m / (k : ℝ) = (2 / k) * m by ring, Real.mul_rpow h2k.le hm]
    have hp : (2 / (k : ℝ)) ^ α ≤ 2 / k := by
      have := Real.rpow_le_rpow_of_exponent_ge h2k h2k1 hα
      simpa using this
    have hmα : 0 ≤ m ^ α := Real.rpow_nonneg hm _
    have hc : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      apply div_nonneg _ (by norm_num); apply mul_nonneg hkpos.le; linarith
    calc (k : ℝ) * ((k : ℝ) - 1) / 2 * ((2 / k) ^ α * m ^ α)
        ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * ((2 / k) * m ^ α) := by gcongr
      _ = ((k : ℝ) - 1) * m ^ α := by field_simp
      _ ≤ (k : ℝ) * m ^ α := by gcongr; linarith
  · intro m α hm hα0 hα1
    have hev : ∀ᶠ x : ℝ in atTop, 2 ^ (2 - α) < x ^ (1 - α) :=
      (tendsto_rpow_atTop (by linarith)).eventually_gt_atTop _
    obtain ⟨X, hX⟩ := eventually_atTop.1 hev
    refine ⟨max 2 (⌈X⌉₊), fun k hk => ?_⟩
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_left _ _) hk
    have hkX : X ≤ k := le_trans (Nat.le_ceil X) (by exact_mod_cast le_trans (le_max_right _ _) hk)
    have hkpos : (0 : ℝ) < k := by linarith
    have hmα : 0 < m ^ α := Real.rpow_pos_of_pos hm _
    rw [show 2 * m / (k : ℝ) = (2 / k) * m by ring, Real.mul_rpow (by positivity) hm.le,
      Real.div_rpow (by norm_num) hkpos.le]
    have key := hX k hkX
    -- k^(1-α) = k / k^α
    have hkα : (0 : ℝ) < (k : ℝ) ^ α := Real.rpow_pos_of_pos hkpos _
    have h1 : (k : ℝ) ^ (1 - α) = k / (k : ℝ) ^ α := by
      rw [Real.rpow_sub hkpos, Real.rpow_one]
    have h2 : (2 : ℝ) ^ (2 - α) = 4 / (2 : ℝ) ^ α := by
      rw [Real.rpow_sub (by norm_num)]; norm_num
    rw [h1, h2] at key
    have h2α : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
    rw [div_lt_div_iff₀ h2α hkα] at key
    -- goal: k * m^α < k(k-1)/2 * (2^α / k^α * m^α)
    have : (k : ℝ) * (k : ℝ) ^ α < ((k : ℝ) * ((k : ℝ) - 1) / 2) * (2 : ℝ) ^ α := by
      nlinarith
    calc (k : ℝ) * m ^ α = ((k : ℝ) * (k : ℝ) ^ α) / (k : ℝ) ^ α * m ^ α := by
          field_simp
      _ < (((k : ℝ) * ((k : ℝ) - 1) / 2) * (2 : ℝ) ^ α) / (k : ℝ) ^ α * m ^ α := by
          gcongr
      _ = (k : ℝ) * ((k : ℝ) - 1) / 2 * ((2 : ℝ) ^ α / (k : ℝ) ^ α * m ^ α) := by ring
