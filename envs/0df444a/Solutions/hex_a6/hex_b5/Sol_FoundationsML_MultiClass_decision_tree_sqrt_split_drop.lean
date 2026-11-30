-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_sqrt_split_drop
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:08:29.624579+00:00
-- url     : https://prove2.me/submissions/7ea9437a-036c-4c90-8be0-a5f7eca31d29

import Mathlib

theorem solution (γ q τ Δ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) (hq0 : 0 < q) (hq1 : q < 1)
    (hτ0 : 2 / 5 ≤ τ) (hτ1 : τ ≤ 3 / 5)
    (hΔ : Δ ≥ τ * (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ))) ^ 2 / 2 *
        ((1 - 2 * q) ^ 2 / (2 * Real.sqrt (q * (1 - q)) ^ 3) + 2 / Real.sqrt (q * (1 - q))) -
      τ * (1 - τ) * (1 - 2 * τ) * (γ * q * (1 - q) / (τ * (1 - τ))) ^ 3 / 6 *
        (3 * (1 - 2 * q) ^ 3 / (4 * Real.sqrt (q * (1 - q)) ^ 5) +
          3 * (1 - 2 * q) / Real.sqrt (q * (1 - q)) ^ 3)) :
    Δ ≥ γ ^ 2 * (1 - 2 * q) ^ 2 * Real.sqrt (q * (1 - q)) / 2 +
      2 * γ ^ 2 * Real.sqrt (q * (1 - q)) ^ 3 := by
  set a : ℝ := q * (1 - q) with ha
  set s : ℝ := Real.sqrt a with hs
  set u : ℝ := τ * (1 - τ) with hu
  have ha0 : 0 < a := by rw [ha]; nlinarith
  have hs0 : 0 < s := Real.sqrt_pos.2 ha0
  have hsa : s ^ 2 = a := Real.sq_sqrt ha0.le
  have hu0 : 6 / 25 ≤ u := by rw [hu]; nlinarith
  have hu1 : u ≤ 1 / 4 := by rw [hu]; nlinarith [sq_nonneg (τ - 1 / 2)]
  have hupos : 0 < u := by linarith
  have hγq : γ * q * (1 - q) = γ * s ^ 2 := by rw [hsa, ha]; ring
  set A : ℝ := (1 - 2 * q) ^ 2 * s / 4 + s ^ 3 with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have e1 : τ * (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ))) ^ 2 / 2 *
      ((1 - 2 * q) ^ 2 / (2 * s ^ 3) + 2 / s) = γ ^ 2 * A / u := by
    rw [← hu, hγq, hA]
    field_simp
    ring
  have e2 : τ * (1 - τ) * (1 - 2 * τ) * (γ * q * (1 - q) / (τ * (1 - τ))) ^ 3 / 6 *
      (3 * (1 - 2 * q) ^ 3 / (4 * s ^ 5) + 3 * (1 - 2 * q) / s ^ 3) =
      γ ^ 3 * ((1 - 2 * τ) * (1 - 2 * q)) * A / (2 * u ^ 2) := by
    rw [← hu, hγq, hA]
    field_simp
    ring
  rw [e1, e2] at hΔ
  have hT1 : 4 * (γ ^ 2 * A) ≤ γ ^ 2 * A / u := by
    rw [le_div_iff₀ hupos]
    have : 0 ≤ γ ^ 2 * A := by positivity
    nlinarith
  have hX : (1 - 2 * τ) * (1 - 2 * q) ≤ 1 / 5 := by
    have h1 : |1 - 2 * τ| ≤ 1 / 5 := by rw [abs_le]; constructor <;> linarith
    have h2 : |1 - 2 * q| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc (1 - 2 * τ) * (1 - 2 * q) ≤ |(1 - 2 * τ) * (1 - 2 * q)| := le_abs_self _
      _ = |1 - 2 * τ| * |1 - 2 * q| := abs_mul _ _
      _ ≤ 1 / 5 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ = 1 / 5 := by norm_num
  have hT2 : γ ^ 3 * ((1 - 2 * τ) * (1 - 2 * q)) * A / (2 * u ^ 2) ≤ 2 * (γ ^ 2 * A) := by
    rw [div_le_iff₀ (by positivity)]
    have hga : 0 ≤ γ ^ 2 * A := by positivity
    have h1 : γ ^ 3 * ((1 - 2 * τ) * (1 - 2 * q)) * A ≤ γ ^ 2 * A * (γ * (1 / 5)) := by
      have : γ ^ 3 * ((1 - 2 * τ) * (1 - 2 * q)) * A =
          γ ^ 2 * A * (γ * ((1 - 2 * τ) * (1 - 2 * q))) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ hga
      exact mul_le_mul_of_nonneg_left hX hγ0
    have h2 : γ ^ 2 * A * (γ * (1 / 5)) ≤ 2 * (γ ^ 2 * A) * (2 * u ^ 2) := by
      have : γ * (1 / 5) ≤ 2 * (2 * u ^ 2) := by nlinarith
      nlinarith
    linarith
  have htarget : γ ^ 2 * (1 - 2 * q) ^ 2 * s / 2 + 2 * γ ^ 2 * s ^ 3 = 2 * (γ ^ 2 * A) := by
    rw [hA]; ring
  rw [htarget]
  linarith
