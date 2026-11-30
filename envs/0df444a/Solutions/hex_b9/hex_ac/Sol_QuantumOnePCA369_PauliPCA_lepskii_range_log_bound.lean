-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lepskii_range_log_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:50:37.356142+00:00
-- url     : https://prove2.me/submissions/cca6181f-598d-4343-b534-092752abbf90

import Mathlib
namespace QuantumOnePCA369.PauliPCA.LBaux
theorem lemma37_log (k p δ : ℝ) (ℓ : ℕ) (hk : 1 ≤ k) (hp : 0 < p) (hp2 : p ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    24 * k / (3 * k * (p ^ 2 + p / 2 ^ ℓ)) ≤ 8 * 2 ^ ℓ / p ^ 2 ∧
    Real.log (8 * 2 ^ ℓ / p ^ 2 * (2 * k * 2 ^ ℓ) / δ) ≤
      6 * ((ℓ : ℝ) + 1) * Real.log (k / (p * δ)) := by
  have hk0 : 0 < k := by linarith
  have h2l : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  constructor
  · have hq : 0 < p ^ 2 + p / 2 ^ ℓ := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ p / 2 ^ ℓ := by positivity
    have : p ^ 2 ≤ p ^ 2 + p / 2 ^ ℓ := by linarith
    have h1 : 24 * k * p ^ 2 ≤ 24 * k * (p ^ 2 + p / 2 ^ ℓ) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : 24 * k * (p ^ 2 + p / 2 ^ ℓ) ≤ 24 * k * (p ^ 2 + p / 2 ^ ℓ) * 2 ^ ℓ :=
      le_mul_of_one_le_right (by positivity) h2l
    nlinarith
  · have harg : 8 * 2 ^ ℓ / p ^ 2 * (2 * k * 2 ^ ℓ) / δ =
        (2 : ℝ) ^ (4 + 2 * ℓ) * k * (1 / p) ^ 2 * (1 / δ) := by
      field_simp; ring
    have hX : k / (p * δ) = k * (1 / p) * (1 / δ) := by field_simp
    have hip : (2 : ℝ) ≤ 1 / p := by rw [le_div_iff₀ hp]; linarith
    have hid : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    have hlp : Real.log 2 ≤ Real.log (1 / p) := Real.log_le_log (by norm_num) hip
    have hld : 0 ≤ Real.log (1 / δ) := Real.log_nonneg hid
    have hlk : 0 ≤ Real.log k := Real.log_nonneg hk
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [harg, hX, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    push_cast
    have hL : Real.log 2 ≤ Real.log k + Real.log (1 / p) + Real.log (1 / δ) := by linarith
    have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    nlinarith [mul_le_mul_of_nonneg_left hL hℓ]
end QuantumOnePCA369.PauliPCA.LBaux
theorem solution :
    ∀ (k p δ : ℝ) (ℓ : ℕ), 1 ≤ k → 0 < p → p ≤ 1 / 2 → 0 < δ → δ ≤ 1 → 24 * k / (3 * k * (p ^ 2 + p / 2 ^ ℓ)) ≤ 8 * 2 ^ ℓ / p ^ 2 ∧ Real.log (8 * 2 ^ ℓ / p ^ 2 * (2 * k * 2 ^ ℓ) / δ) ≤ 6 * ((ℓ : ℝ) + 1) * Real.log (k / (p * δ)) := by
  intro k p δ ℓ hk hp hp2 hδ hδ1
  exact QuantumOnePCA369.PauliPCA.LBaux.lemma37_log k p δ ℓ hk hp hp2 hδ hδ1
