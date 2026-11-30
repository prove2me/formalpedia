-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.davis_kahan_small_t_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:43:18.333712+00:00
-- url     : https://prove2.me/submissions/ba8c686c-a1da-4666-bae8-828f4d150d3d

import Mathlib
namespace QuantumOnePCA369.PauliPCA.SCaux
theorem small_t_chain (lam V τ t k e s c : ℝ) (hlam : 0 < lam) (hV : 0 < V) (hτ : 0 ≤ τ)
    (hτt : τ ≤ t) (htV : t < lam * V / 2) (hk : 1 ≤ k) (he : 0 ≤ e) (hs : 0 ≤ s)
    (hc : (lam * V + t) / 4 ≤ c)
    (h4 : c * s ≤ (Real.sqrt (τ ^ 2 / k + 2 * τ * e) + 2 * e) * Real.sqrt V) :
    s ^ 2 ≤ 16 * V / (lam * V + t) ^ 2 * (Real.sqrt (τ ^ 2 / k + 2 * τ * e) + 2 * e) ^ 2 ∧
    16 * V / (lam * V + t) ^ 2 * (Real.sqrt (τ ^ 2 / k + 2 * τ * e) + 2 * e) ^ 2 ≤
      32 / (lam * (lam * V + t)) * (τ ^ 2 / k + 2 * τ * e + 4 * e ^ 2) ∧
    32 / (lam * (lam * V + t)) * (τ ^ 2 / k + 2 * τ * e + 4 * e ^ 2) ≤
      160 / (lam * (lam * V + t)) * (τ ^ 2 / k + k * e ^ 2) ∧
    160 / (lam * (lam * V + t)) * (τ ^ 2 / k + k * e ^ 2) ≤
      80 * τ / (lam * k) + 160 * k * e ^ 2 / (lam * (lam * V + t)) := by
  have hk0 : 0 < k := by linarith
  have ht0 : 0 ≤ t := le_trans hτ hτt
  have hD : 0 < lam * V + t := by nlinarith [mul_pos hlam hV]
  set A := τ ^ 2 / k + 2 * τ * e with hA
  have hA0 : 0 ≤ A := by positivity
  set X := Real.sqrt A + 2 * e with hX
  have hX0 : 0 ≤ X := by positivity
  have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0
  have hsqV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (lam * V + t) * s ≤ 4 * (X * Real.sqrt V) := by nlinarith
    have h2 : ((lam * V + t) * s) ^ 2 ≤ (4 * (X * Real.sqrt V)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  · have hX2 : X ^ 2 ≤ 2 * A + 8 * e ^ 2 := by
      rw [hX]; nlinarith [sq_nonneg (Real.sqrt A - 2 * e)]
    have hl : 16 * V / (lam * V + t) ^ 2 * X ^ 2 ≤ 16 * V / (lam * V + t) ^ 2 * (2 * A + 8 * e ^ 2) :=
      mul_le_mul_of_nonneg_left hX2 (by positivity)
    have hr : 16 * V / (lam * V + t) ^ 2 * (2 * A + 8 * e ^ 2) ≤
        32 / (lam * (lam * V + t)) * (A + 4 * e ^ 2) := by
      have hB : 0 ≤ A + 4 * e ^ 2 := by positivity
      have : 16 * V / (lam * V + t) ^ 2 * (2 * A + 8 * e ^ 2) =
          32 * V / (lam * V + t) ^ 2 * (A + 4 * e ^ 2) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ hB
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ 32 * lam * V * (lam * V + t) * t := by positivity
      nlinarith
    linarith
  · have key : A + 4 * e ^ 2 ≤ 5 * (τ ^ 2 / k + k * e ^ 2) := by
      have hy : 2 * τ * e ≤ τ ^ 2 / k + k * e ^ 2 := by
        rw [div_add' _ _ _ hk0.ne', le_div_iff₀ hk0]
        nlinarith [sq_nonneg (τ - k * e)]
      have hq : 0 ≤ τ ^ 2 / k := by positivity
      have : e ^ 2 ≤ k * e ^ 2 := by nlinarith [sq_nonneg e]
      rw [hA]; nlinarith
    have : 160 / (lam * (lam * V + t)) * (τ ^ 2 / k + k * e ^ 2) =
        32 / (lam * (lam * V + t)) * (5 * (τ ^ 2 / k + k * e ^ 2)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left key (by positivity)
  · have hsplit : 160 / (lam * (lam * V + t)) * (τ ^ 2 / k + k * e ^ 2) =
        160 * τ ^ 2 / (k * lam * (lam * V + t)) + 160 * k * e ^ 2 / (lam * (lam * V + t)) := by
      field_simp
    rw [hsplit]
    have : 160 * τ ^ 2 / (k * lam * (lam * V + t)) ≤ 80 * τ / (lam * k) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 2 * τ ≤ lam * V + t := by linarith
      have := mul_le_mul_of_nonneg_left h2
        (by positivity : (0 : ℝ) ≤ 80 * τ * k * lam)
      nlinarith
    linarith
end QuantumOnePCA369.PauliPCA.SCaux
theorem solution :
    ∀ (lam V τ t k e s c : ℝ), 0 < lam → 0 < V → 0 ≤ τ → τ ≤ t → t < lam * V / 2 → 1 ≤ k → 0 ≤ e → 0 ≤ s → (lam * V + t) / 4 ≤ c → c * s ≤ (Real.sqrt (τ ^ 2 / k + 2 * τ * e) + 2 * e) * Real.sqrt V → s ^ 2 ≤ 16 * V / (lam * V + t) ^ 2 * (Real.sqrt (τ ^ 2 / k + 2 * τ * e) + 2 * e) ^ 2 ∧ 16 * V / (lam * V + t) ^ 2 * (Real.sqrt (τ ^ 2 / k + 2 * τ * e) + 2 * e) ^ 2 ≤ 32 / (lam * (lam * V + t)) * (τ ^ 2 / k + 2 * τ * e + 4 * e ^ 2) ∧ 32 / (lam * (lam * V + t)) * (τ ^ 2 / k + 2 * τ * e + 4 * e ^ 2) ≤ 160 / (lam * (lam * V + t)) * (τ ^ 2 / k + k * e ^ 2) ∧ 160 / (lam * (lam * V + t)) * (τ ^ 2 / k + k * e ^ 2) ≤ 80 * τ / (lam * k) + 160 * k * e ^ 2 / (lam * (lam * V + t)) := by
  intro lam V τ t k e s c hlam hV hτ hτt htV hk he hs hc h4
  exact QuantumOnePCA369.PauliPCA.SCaux.small_t_chain lam V τ t k e s c hlam hV hτ hτt htV hk he hs hc h4
