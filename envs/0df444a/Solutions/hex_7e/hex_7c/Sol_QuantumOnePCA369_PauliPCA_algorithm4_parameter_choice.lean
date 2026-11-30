-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.algorithm4_parameter_choice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:26:51.782867+00:00
-- url     : https://prove2.me/submissions/512948b4-da35-4e15-a012-e4da2f8b7c3a

import Mathlib
namespace QuantumOnePCA369.PauliPCA.PKaux
theorem param_choice (n : ℕ) (Δ η ε : ℝ) (hn : 1 ≤ n) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hε : 0 < ε)
    (hεη : ε ≤ η) :
    (n : ℝ) * (ε * Δ / n) / Δ = ε ∧
    (n : ℝ) * η / (Δ * (⌈(n : ℝ) * η / (Δ * ε)⌉₊ : ℝ)) ≤ ε ∧
    (n : ℝ) / Δ ≤ (⌈(n : ℝ) * η / (Δ * ε)⌉₊ : ℝ) ∧
    1 / Δ ≤ (⌈(n : ℝ) * η / (Δ * ε)⌉₊ : ℝ) ∧
    (n : ℝ) ≤ (⌈(n : ℝ) * η / (Δ * ε)⌉₊ : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set x := (n : ℝ) * η / (Δ * ε)
  have hk : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hη : 0 < η := lt_of_lt_of_le hε hεη
  have hx : (n : ℝ) / Δ ≤ x := by
    rw [show x = (n : ℝ) * η / (Δ * ε) from rfl, div_le_div_iff₀ hΔ (by positivity)]
    have : (n : ℝ) * Δ * ε ≤ n * Δ * η := by
      apply mul_le_mul_of_nonneg_left hεη; positivity
    nlinarith
  have hxpos : 0 < x := by positivity
  have h1 : (n : ℝ) / Δ ≤ (⌈x⌉₊ : ℝ) := hx.trans hk
  have h2 : 1 / Δ ≤ (n : ℝ) / Δ := div_le_div_of_nonneg_right hn1 hΔ.le
  have h3 : (n : ℝ) ≤ (n : ℝ) / Δ := by
    rw [le_div_iff₀ hΔ]; nlinarith
  refine ⟨by field_simp, ?_, h1, h2.trans h1, h3.trans h1⟩
  have hkpos : 0 < (⌈x⌉₊ : ℝ) := lt_of_lt_of_le hxpos hk
  rw [div_le_iff₀ (by positivity)]
  have : (n : ℝ) * η = x * (Δ * ε) := by
    rw [show x = (n : ℝ) * η / (Δ * ε) from rfl, div_mul_cancel₀]; positivity
  rw [this]
  have := mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ Δ * ε)
  linarith
end QuantumOnePCA369.PauliPCA.PKaux
theorem solution :
    ∀ (n : ℕ) (Δ η ε : ℝ), 1 ≤ n → 0 < Δ → Δ ≤ 1 → 0 < ε → ε ≤ η → (n : ℝ) * (ε * Δ / n) / Δ = ε ∧ (n : ℝ) * η / (Δ * (⌈(n : ℝ) * η / (Δ * ε)⌉₊ : ℝ)) ≤ ε ∧ (n : ℝ) / Δ ≤ (⌈(n : ℝ) * η / (Δ * ε)⌉₊ : ℝ) ∧ 1 / Δ ≤ (⌈(n : ℝ) * η / (Δ * ε)⌉₊ : ℝ) ∧ (n : ℝ) ≤ (⌈(n : ℝ) * η / (Δ * ε)⌉₊ : ℝ) := by
  intro n Δ η ε hn hΔ hΔ1 hε hεη
  exact QuantumOnePCA369.PauliPCA.PKaux.param_choice n Δ η ε hn hΔ hΔ1 hε hεη
