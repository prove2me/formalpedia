-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.summed_variance_proxy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:11:49.043761+00:00
-- url     : https://prove2.me/submissions/cf28341c-a1a2-4048-9ebc-5f7b20326939

import Mathlib
namespace QuantumOnePCA369.PauliPCA.SMaux
theorem ratio_bound (k p : ℝ) (ℓ : ℕ) (hk : 0 < k) (hp : 0 < p) :
    24 * k / (3 * k * (p ^ 2 + p / 2 ^ ℓ)) ≤ 8 * 2 ^ ℓ / p ^ 2 := by
  have h2 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have h2p : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hden : 0 < p ^ 2 + p / 2 ^ ℓ := by positivity
  have e : 24 * k / (3 * k * (p ^ 2 + p / 2 ^ ℓ)) = 8 / (p ^ 2 + p / 2 ^ ℓ) := by
    field_simp; ring
  rw [e, div_le_div_iff₀ hden (by positivity)]
  have : p ^ 2 ≤ 2 ^ ℓ * (p ^ 2 + p / 2 ^ ℓ) := by
    have h3 : 2 ^ ℓ * (p ^ 2 + p / 2 ^ ℓ) = 2 ^ ℓ * p ^ 2 + p := by field_simp
    rw [h3]; nlinarith [sq_nonneg p]
  nlinarith
theorem summed_proxy {S : Type*} [Fintype S] (k p : ℝ) (ℓ : ℕ) (hk : 0 ≤ k) (hp : 0 < p)
    (hS : Fintype.card S = 2 ^ ℓ) (t : S → ℝ) (ht : ∀ s, 0 ≤ t s) (hsum : ∑ s, t s ≤ 1) :
    ∑ s ∈ Finset.univ.filter (fun s => p ≤ t s), 3 * k * (t s ^ 2 + t s / 2 ^ ℓ) / t s
      ≤ 6 * k := by
  have h2p : (0 : ℝ) < 2 ^ ℓ := by positivity
  have e : ∀ s ∈ Finset.univ.filter (fun s => p ≤ t s),
      3 * k * (t s ^ 2 + t s / 2 ^ ℓ) / t s = 3 * k * (t s + 1 / 2 ^ ℓ) := by
    intro s hs
    have hts : 0 < t s := hp.trans_le (Finset.mem_filter.1 hs).2
    field_simp
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : ∑ s ∈ Finset.univ.filter (fun s => p ≤ t s), t s ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun s _ _ => ht s)).trans hsum
  have h2 : ∑ s ∈ Finset.univ.filter (fun s => p ≤ t s), (1 : ℝ) / 2 ^ ℓ ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter (fun s => p ≤ t s)).card : ℝ) ≤ 2 ^ ℓ := by
      have := Finset.card_filter_le (Finset.univ : Finset S) (fun s => p ≤ t s)
      rw [Finset.card_univ, hS] at this
      exact_mod_cast this
    rw [mul_one_div, div_le_one h2p]
    exact hc
  nlinarith
end QuantumOnePCA369.PauliPCA.SMaux
theorem solution :
    ∀ {S : Type} [Fintype S] (k p : ℝ) (ℓ : ℕ), 0 ≤ k → 0 < p → Fintype.card S = 2 ^ ℓ → ∀ (t : S → ℝ), (∀ s, 0 ≤ t s) → ∑ s, t s ≤ 1 → ∑ s ∈ Finset.univ.filter (fun s => p ≤ t s), 3 * k * (t s ^ 2 + t s / 2 ^ ℓ) / t s ≤ 6 * k := by
  intro S _ k p ℓ hk hp hS t ht hsum
  exact QuantumOnePCA369.PauliPCA.SMaux.summed_proxy k p ℓ hk hp hS t ht hsum
