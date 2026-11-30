-- Prove2me | solution 2 for GRH.primitive_nonprincipal_prime_only_fourth_power_ramp_windows
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:42:33.568851+00:00
-- url     : https://prove2.me/submissions/8947145f-0fd4-449c-ac8c-c6b87c0406eb

import Theorems.hex_eb.hex_89.Thm_GRH_primitive_nonprincipal_fourth_power_ramp_window_certificates
import Theorems.hex_92.hex_2c.Thm_GRH_prime_only_corrected_ramp_sqrt_error
import Mathlib

open Finset ArithmeticFunction

theorem solution :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ θ : ℝ, 1/2 < θ → θ ≤ (0.8749570698:ℝ) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧
          ∀ j : ℕ, K ≤ j → (j-1)^4 ≤ ⌊((K^4 : ℕ):ℝ)^(1+δ)⌋₊+1 →
          let k := j^4
          (∑ n ∈ range (k+1) with n.Prime, Real.log n * (χ (n:ZMod q)).re *
            max ((k:ℝ)/(n:ℝ)-1) 0) +
              (k:ℝ) * ((deriv χ.LFunction 1 / χ.LFunction 1).re +
              ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n) * (χ (n:ZMod q)).re / n) ≤
              C*(k:ℝ)^θ := by
  intro q _ χ hp hn θ hθ hr
  obtain ⟨δ, C, hδ, hC, windows⟩ :=
    GRH.primitive_nonprincipal_fourth_power_ramp_window_certificates q χ hp hn θ hθ hr
  obtain ⟨E, hE, comparison⟩ := GRH.prime_only_corrected_ramp_sqrt_error
  let b : ℕ → ℝ := fun n => (χ (n : ZMod q)).re
  have hb (n : ℕ) : |b n| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  refine ⟨δ, C + E, hδ, add_nonneg hC hE, ?_⟩
  intro K₀
  obtain ⟨K, hK₀, hK₁, bound⟩ := windows K₀
  refine ⟨K, hK₀, hK₁, ?_⟩
  intro j hj hpad
  let k := j ^ 4
  have hk : 1 ≤ k := Nat.one_le_pow _ _ (hK₁.trans hj)
  have hkReal : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hroot : Real.sqrt (k : ℝ) ≤ (k : ℝ) ^ θ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hkReal hθ.le
  have err := (comparison b hb).2 k hk (deriv χ.LFunction 1 / χ.LFunction 1).re
  have primes :
      (∑ n ∈ range (k + 1) with n.Prime, vonMangoldt n * b n *
        max ((k : ℝ) / (n : ℝ) - 1) 0) =
      (∑ n ∈ range (k + 1) with n.Prime, Real.log n * b n *
        max ((k : ℝ) / (n : ℝ) - 1) 0) := by
    apply sum_congr rfl
    intro n hn
    rw [vonMangoldt_apply_prime (mem_filter.mp hn).2]
  rw [primes] at err
  have lowerError := (abs_le.mp err).1
  have upper := bound j hj hpad
  change
    (∑ n ∈ range (k + 1), vonMangoldt n * b n * max ((k : ℝ)/(n : ℝ)-1) 0) +
      (k : ℝ) * (deriv χ.LFunction 1 / χ.LFunction 1).re ≤ C * (k : ℝ) ^ θ at upper
  change
    (∑ n ∈ range (k + 1) with n.Prime, Real.log n * b n *
      max ((k : ℝ)/(n : ℝ)-1) 0) +
      (k : ℝ) * ((deriv χ.LFunction 1 / χ.LFunction 1).re +
      ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n) * b n / n) ≤
      (C + E) * (k : ℝ) ^ θ
  have hError := mul_le_mul_of_nonneg_left hroot hE
  linarith [lowerError, upper, hError]
