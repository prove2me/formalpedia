-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pruning_growth_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:13:19.032329+00:00
-- url     : https://prove2.me/submissions/bf41187c-ce9b-4c22-a003-e3cd5a94a3f7

import Mathlib
open Matrix
namespace QuantumOnePCA369.PauliPCA.PYaux
theorem proj_pythagoras {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (hH : Pᴴ = P) (hI : P * P = P)
    (v : Fin N → ℂ) :
    star v ⬝ᵥ v = star v ⬝ᵥ (P *ᵥ v) + star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) := by
  have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hI]
    abel
  have e : star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) = star v ⬝ᵥ ((1 - P) *ᵥ v) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hQ]
  rw [e, sub_mulVec, one_mulVec, dotProduct_sub]
  ring
theorem growth_factor (c k : ℝ) (n ℓ : ℕ) (hc : 0 ≤ c) (hk : 0 < k) (hℓ : ℓ ≤ n) :
    (1 + c / k) ^ ℓ ≤ Real.exp (c * n / k) ∧ ((n : ℝ) ≤ k → (1 + c / k) ^ ℓ ≤ Real.exp c) := by
  have hx : 0 ≤ c / k := div_nonneg hc hk.le
  have h1 : (1 + c / k) ^ ℓ ≤ Real.exp (c / k) ^ ℓ := by
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp (c / k); linarith
  have h2 : Real.exp (c / k) ^ ℓ = Real.exp (c / k * ℓ) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h3 : c / k * ℓ ≤ c * n / k := by
    have : (ℓ : ℝ) ≤ n := by exact_mod_cast hℓ
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hk]
    exact mul_le_mul_of_nonneg_left this hc
  have hmain : (1 + c / k) ^ ℓ ≤ Real.exp (c * n / k) :=
    h1.trans (h2 ▸ Real.exp_le_exp.2 h3)
  refine ⟨hmain, fun hnk => hmain.trans (Real.exp_le_exp.2 ?_)⟩
  rw [div_le_iff₀ hk]
  exact mul_le_mul_of_nonneg_left hnk hc
end QuantumOnePCA369.PauliPCA.PYaux
theorem solution :
    ∀ (c k : ℝ) (n ℓ : ℕ), 0 ≤ c → 0 < k → ℓ ≤ n → (1 + c / k) ^ ℓ ≤ Real.exp (c * n / k) ∧ ((n : ℝ) ≤ k → (1 + c / k) ^ ℓ ≤ Real.exp c) := by
  intro c k n ℓ hc hk hℓ
  exact QuantumOnePCA369.PauliPCA.PYaux.growth_factor c k n ℓ hc hk hℓ
