-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_entropy_split_drop
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:07:22.574597+00:00
-- url     : https://prove2.me/submissions/c78f6ced-afe7-45db-886a-a4e5274297aa

import Mathlib

theorem solution (γ q τ Δ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) (hq0 : 0 < q) (hq1 : q < 1)
    (hτ0 : 2 / 5 ≤ τ) (hτ1 : τ ≤ 3 / 5)
    (hΔ : Δ ≥ τ * (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ))) ^ 2 / (2 * q * (1 - q)) -
      τ * (1 - τ) * (1 - 2 * τ) * (γ * q * (1 - q) / (τ * (1 - τ))) ^ 3 * (1 - 2 * q) /
        (6 * (q * (1 - q)) ^ 2)) :
    Δ ≥ γ ^ 2 * q * (1 - q) := by
  set a : ℝ := q * (1 - q) with ha
  set u : ℝ := τ * (1 - τ) with hu
  have ha0 : 0 < a := by rw [ha]; nlinarith
  have hu0 : 6 / 25 ≤ u := by rw [hu]; nlinarith
  have hu1 : u ≤ 1 / 4 := by rw [hu]; nlinarith [sq_nonneg (τ - 1 / 2)]
  have hupos : 0 < u := by linarith
  have e1 : τ * (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ))) ^ 2 / (2 * q * (1 - q)) =
      γ ^ 2 * a / (2 * u) := by
    rw [← hu]
    have : γ * q * (1 - q) = γ * a := by rw [ha]; ring
    rw [this, show 2 * q * (1 - q) = 2 * a by rw [ha]; ring]
    field_simp
  have e2 : τ * (1 - τ) * (1 - 2 * τ) * (γ * q * (1 - q) / (τ * (1 - τ))) ^ 3 * (1 - 2 * q) /
      (6 * (q * (1 - q)) ^ 2) = γ ^ 3 * a * ((1 - 2 * τ) * (1 - 2 * q)) / (6 * u ^ 2) := by
    rw [← hu, ← ha]
    have : γ * q * (1 - q) = γ * a := by rw [ha]; ring
    rw [this]
    field_simp
  rw [e1, e2] at hΔ
  -- first term ≥ 2 γ² a
  have hT1 : 2 * (γ ^ 2 * a) ≤ γ ^ 2 * a / (2 * u) := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ γ ^ 2 * a := by positivity
    nlinarith
  -- second term ≤ γ² a
  have hX : (1 - 2 * τ) * (1 - 2 * q) ≤ 1 / 5 := by
    have h1 : |1 - 2 * τ| ≤ 1 / 5 := by rw [abs_le]; constructor <;> linarith
    have h2 : |1 - 2 * q| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc (1 - 2 * τ) * (1 - 2 * q) ≤ |(1 - 2 * τ) * (1 - 2 * q)| := le_abs_self _
      _ = |1 - 2 * τ| * |1 - 2 * q| := abs_mul _ _
      _ ≤ 1 / 5 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ = 1 / 5 := by norm_num
  have hT2 : γ ^ 3 * a * ((1 - 2 * τ) * (1 - 2 * q)) / (6 * u ^ 2) ≤ γ ^ 2 * a := by
    rw [div_le_iff₀ (by positivity)]
    have hga : 0 ≤ γ ^ 2 * a := by positivity
    have hu2 : (6 / 25) ^ 2 ≤ u ^ 2 := by nlinarith
    have h1 : γ ^ 3 * a * ((1 - 2 * τ) * (1 - 2 * q)) ≤ γ ^ 2 * a * (γ * (1 / 5)) := by
      have : γ ^ 3 * a * ((1 - 2 * τ) * (1 - 2 * q)) = γ ^ 2 * a * (γ * ((1 - 2 * τ) * (1 - 2 * q))) := by
        ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ hga
      exact mul_le_mul_of_nonneg_left hX hγ0
    have h2 : γ ^ 2 * a * (γ * (1 / 5)) ≤ γ ^ 2 * a * (6 * u ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hga
      nlinarith
    linarith
  linarith
