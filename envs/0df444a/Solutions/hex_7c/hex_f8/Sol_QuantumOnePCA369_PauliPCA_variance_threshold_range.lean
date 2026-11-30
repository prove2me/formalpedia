-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.variance_threshold_range
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:13:32.236564+00:00
-- url     : https://prove2.me/submissions/284d6b40-b376-4810-bae3-b0c19769e186

import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix
namespace QuantumOnePCA369.PauliPCA.BRaux
theorem l36_assembly {d : ℕ} (k t : ℝ) (ℓ : ℕ) (V1 V2 m : Matrix (Fin d) (Fin d) ℂ)
    (hk : 1 ≤ k) (ht : 0 ≤ t) (h1 : ‖V1‖ ≤ 2 * k / 2 ^ ℓ * t) (h2 : ‖V2‖ ≤ 2 * k * t ^ 2)
    (hm : ‖m‖ ≤ t) :
    ‖V1 + V2 + m * m‖ ≤ 3 * k * (t ^ 2 + t / 2 ^ ℓ) := by
  have hmm : ‖m * m‖ ≤ t ^ 2 := by
    calc ‖m * m‖ ≤ ‖m‖ * ‖m‖ := norm_mul_le _ _
      _ ≤ t * t := mul_le_mul hm hm (norm_nonneg _) ht
      _ = t ^ 2 := by ring
  have h2l : (0 : ℝ) < 2 ^ ℓ := by positivity
  have e1 : 2 * k / 2 ^ ℓ * t = 2 * k * (t / 2 ^ ℓ) := by field_simp
  have hq : 0 ≤ t / 2 ^ ℓ := by positivity
  calc ‖V1 + V2 + m * m‖ ≤ ‖V1‖ + ‖V2‖ + ‖m * m‖ := norm_add₃_le
    _ ≤ 2 * k * (t / 2 ^ ℓ) + 2 * k * t ^ 2 + t ^ 2 := by rw [← e1]; linarith
    _ ≤ 3 * k * (t ^ 2 + t / 2 ^ ℓ) := by nlinarith [sq_nonneg t]
theorem beta_range (k p t : ℝ) (ℓ : ℕ) (hk : 0 ≤ k) (hp : 0 ≤ p) (hpt : p ≤ t) (ht1 : t ≤ 1) :
    3 * k * (p ^ 2 + p / 2 ^ ℓ) ≤ 3 * k * (t ^ 2 + t / 2 ^ ℓ) ∧
      3 * k * (t ^ 2 + t / 2 ^ ℓ) ≤ 24 * k := by
  have h2l : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have ht0 : 0 ≤ t := hp.trans hpt
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : p / 2 ^ ℓ ≤ t / 2 ^ ℓ := div_le_div_of_nonneg_right hpt (by positivity)
    nlinarith
  · have : t / 2 ^ ℓ ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have : t ^ 2 + t / 2 ^ ℓ ≤ 8 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hk]
end QuantumOnePCA369.PauliPCA.BRaux
theorem solution :
    ∀ (k p t : ℝ) (ℓ : ℕ), 0 ≤ k → 0 ≤ p → p ≤ t → t ≤ 1 → 3 * k * (p ^ 2 + p / 2 ^ ℓ) ≤ 3 * k * (t ^ 2 + t / 2 ^ ℓ) ∧ 3 * k * (t ^ 2 + t / 2 ^ ℓ) ≤ 24 * k := by
  intro k p t ℓ hk hp hpt ht1
  exact QuantumOnePCA369.PauliPCA.BRaux.beta_range k p t ℓ hk hp hpt ht1
