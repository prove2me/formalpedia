-- Prove2me | solution 1 for ElliottHalberstam.exists_sum_inv_totient_div_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:05:25.352681+00:00
-- url     : https://prove2.me/submissions/9590b26e-cd14-4655-a85e-2cfcf2af83ad

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam
import Theorems.hex_9f.hex_26.Thm_ElliottHalberstam_inv_totient_le

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution :
    ∃ K : ℝ, ∀ Q : ℕ, ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ / k ≤ K := by
  set f : ℕ → ℝ := fun k ↦ ((k.totient : ℝ))⁻¹ / k with hf
  set g : ℕ → ℝ := fun k ↦ 3 * (1 / (k : ℝ) ^ ((3 : ℝ) / 2)) with hg
  have hg_sum : Summable g :=
    (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 3
  have hf0 : ∀ k, 0 ≤ f k := fun k ↦ by positivity
  have hfg : ∀ k, f k ≤ g k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hf, hg]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hpow : (k : ℝ) ^ ((3 : ℝ) / 2) = k * √(k : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add hk0, Real.rpow_one]
    simp only [hf, hg]
    rw [hpow, div_eq_mul_inv, mul_one_div]
    calc ((k.totient : ℝ))⁻¹ * (k : ℝ)⁻¹ ≤ 3 / √(k : ℝ) * (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (inv_totient_le hk) (by positivity)
      _ = 3 / (k * √(k : ℝ)) := by field_simp
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf0 hfg hg_sum
  exact ⟨∑' k, f k, fun Q ↦ hf_sum.sum_le_tsum _ fun k _ ↦ hf0 k⟩
