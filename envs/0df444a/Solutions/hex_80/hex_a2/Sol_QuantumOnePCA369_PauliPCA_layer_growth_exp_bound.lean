-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.layer_growth_exp_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:14:46.288033+00:00
-- url     : https://prove2.me/submissions/b795b047-900b-4ab3-a0d1-cb1b71b5a01d

import Mathlib
namespace QuantumOnePCA369.PauliPCA.EXaux
theorem growth_exp (c k : ℝ) (L n : ℕ) (hc : 0 ≤ c) (hk : 0 < k) (hL : L ≤ n) :
    (1 + c / k) ^ L ≤ Real.exp (c * n / k) ∧ c * (1 + c / k) ^ (L - 1) ≤ c * Real.exp (c * n / k) := by
  have hx : 0 ≤ c / k := div_nonneg hc hk.le
  have hmono : ∀ M : ℕ, M ≤ n → (1 + c / k) ^ M ≤ Real.exp (c * n / k) := by
    intro M hM
    calc (1 + c / k) ^ M ≤ Real.exp (c / k) ^ M :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (c / k)]) M
      _ = Real.exp (M * (c / k)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (c * n / k) := by
          apply Real.exp_le_exp.2
          rw [mul_div_assoc', mul_comm (M : ℝ) c]
          apply div_le_div_of_nonneg_right _ hk.le
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hM) hc
  exact ⟨hmono L hL, mul_le_mul_of_nonneg_left (hmono (L - 1) (by omega)) hc⟩
end QuantumOnePCA369.PauliPCA.EXaux
theorem solution :
    ∀ (c k : ℝ) (L n : ℕ), 0 ≤ c → 0 < k → L ≤ n → (1 + c / k) ^ L ≤ Real.exp (c * n / k) ∧ c * (1 + c / k) ^ (L - 1) ≤ c * Real.exp (c * n / k) := by
  intro c k L n hc hk hL
  exact QuantumOnePCA369.PauliPCA.EXaux.growth_exp c k L n hc hk hL
