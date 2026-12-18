-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_2_iteration_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:10:13.486485+00:00
-- url     : https://prove2.me/submissions/c9358d46-062f-4c53-a33f-757da7ec3e40

import Mathlib

namespace CarbonPricingTraffic.It52

theorem main (L : ℝ) (η μ : ℕ) (hη : 1 ≤ η) (hμ : 1 ≤ μ) (w : ℕ → ℝ)
    (n : ℕ) (h0 : w 0 ≤ L) (hhalf : ∀ k < n, w (k + 1) ≤ w k / 2)
    (hgap : 1 / ((η : ℝ) * μ) ^ (2 * η) ≤ w n) :
    (n : ℝ) ≤ Real.logb 2 (L * ((η : ℝ) * μ) ^ (2 * η)) ∧
      Real.logb 2 (L * ((η : ℝ) * μ) ^ (2 * η)) =
        Real.logb 2 L + 2 * η * (Real.logb 2 η + Real.logb 2 μ) := by
  have hη' : (1 : ℝ) ≤ η := by exact_mod_cast hη
  have hμ' : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hP : 0 < ((η : ℝ) * μ) ^ (2 * η) := by positivity
  have hw : ∀ k ≤ n, w k * 2 ^ k ≤ L := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have h2 := hhalf k (by omega)
      have hp : (0 : ℝ) < 2 ^ k := by positivity
      calc w (k + 1) * 2 ^ (k + 1) = (w (k + 1) * 2) * 2 ^ k := by ring
        _ ≤ w k * 2 ^ k := by
            apply mul_le_mul_of_nonneg_right _ hp.le; linarith
        _ ≤ L := this
  have hn := hw n le_rfl
  have hwpos : 0 < w n := lt_of_lt_of_le (by positivity) hgap
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hn
  have h2n : (2 : ℝ) ^ n ≤ L * ((η : ℝ) * μ) ^ (2 * η) := by
    have h1 : 1 ≤ w n * ((η : ℝ) * μ) ^ (2 * η) := by
      rw [div_le_iff₀ hP] at hgap; linarith
    calc (2 : ℝ) ^ n ≤ (w n * ((η : ℝ) * μ) ^ (2 * η)) * 2 ^ n := by
          have : (0 : ℝ) ≤ 2 ^ n := by positivity
          nlinarith
      _ = (w n * 2 ^ n) * ((η : ℝ) * μ) ^ (2 * η) := by ring
      _ ≤ L * ((η : ℝ) * μ) ^ (2 * η) := mul_le_mul_of_nonneg_right hn hP.le
  refine ⟨?_, ?_⟩
  · have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2n
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  · rw [Real.logb_mul hL.ne' hP.ne', Real.logb_pow,
      Real.logb_mul (by positivity) (by positivity)]
    push_cast; ring

end CarbonPricingTraffic.It52

theorem solution (L : ℝ) (η μ : ℕ) (hη : 1 ≤ η) (hμ : 1 ≤ μ) (w : ℕ → ℝ)
    (n : ℕ) (h0 : w 0 ≤ L) (hhalf : ∀ k < n, w (k + 1) ≤ w k / 2)
    (hgap : 1 / ((η : ℝ) * μ) ^ (2 * η) ≤ w n) :
    (n : ℝ) ≤ Real.logb 2 (L * ((η : ℝ) * μ) ^ (2 * η)) ∧
      Real.logb 2 (L * ((η : ℝ) * μ) ^ (2 * η)) =
        Real.logb 2 L + 2 * η * (Real.logb 2 η + Real.logb 2 μ) :=
  CarbonPricingTraffic.It52.main L η μ hη hμ w n h0 hhalf hgap
