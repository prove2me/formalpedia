-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a376499
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:58:19.124969+00:00
-- url     : https://prove2.me/submissions/5a343bb6-33b2-4cbd-a198-00d2b7d1f704

import Mathlib
import Definitions.hex_6e.hex_26.Def_Sublemma_Rem_oeis_a376499

set_option autoImplicit false

open Problem

open Finset Complex Problem
open scoped Real

theorem solution : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∃ z : ℤ, entry n k / (2*n+1) = z := by
  intro n k _ hk
  have hM : (2 * n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
  set ζ := exp (2 * π * I / (2 * n + 1))
  have h0 : ζ ≠ 0 := exp_ne_zero _
  have hζ : ζ ^ (2 * n + 1) = 1 := by rw [← exp_nat_mul]; push_cast; rw [mul_div_cancel₀ _ hM, exp_two_pi_mul_I]
  set f := fun t : ℕ => (ζ ^ t - ζ⁻¹ ^ t) ^ (2 * k)
  set ξ := fun r => ζ ^ r * ζ⁻¹ ^ (2 * k - r)
  set c := fun r => if ξ r = 1 then (-1 : ℤ) ^ (2 * k - r) * (2 * k).choose r else 0
  have hT : ∑ t ∈ range (2 * n + 1), f t = (2 * n + 1) * ∑ r ∈ range (2 * k + 1), (c r : ℂ) := by
    simp only [f, sub_eq_add_neg, add_pow, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    have : ∀ t, (ζ ^ t) ^ r * (-ζ⁻¹ ^ t) ^ (2 * k - r) * ((2 * k).choose r : ℂ) =
        (-1) ^ (2 * k - r) * (2 * k).choose r * ξ r ^ t := fun t => by
      rw [neg_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm t, mul_comm t]; ring
    rw [sum_congr rfl fun t _ => this t, ← mul_sum]
    by_cases h : ξ r = 1
    · simp [c, h]; ring
    · rw [geom_sum_eq h, mul_pow, ← pow_mul, ← pow_mul, mul_comm r, mul_comm (2 * k - r), pow_mul, pow_mul,
        inv_pow, hζ]
      simp [c, h]
  have hf : ∀ s ≤ 2 * n + 1, f (2 * n + 1 - s) = f s := fun s hs => by
    simp only [f, pow_sub₀ _ h0 hs, inv_pow, hζ, one_mul, inv_inv]
    rw [← neg_sub, (even_two_mul k).neg_pow]
  have h2 : ∑ t ∈ range (2 * n + 1), f t = 2 * ∑ j ∈ range n, f (j + 1) := by
    have : f 0 = 0 := by simp [f, zero_pow (by omega : 2 * k ≠ 0)]
    rw [sum_range_succ', show 2 * n = n + n by ring, sum_range_add, two_mul, this, add_zero, ← sum_range_reflect]
    exact congr_arg _ (sum_congr rfl fun j hj => by
      rw [← hf (n - 1 - j + 1) (by omega)]; congr 1; simp at hj; omega)
  have hE : (entry n k : ℂ) = (-1) ^ k * ∑ j ∈ range n, f (j + 1) := by
    simp only [entry, angle, mul_sum]; push_cast
    refine sum_congr rfl fun j _ => ?_
    have e1 : ζ ^ (j + 1) = exp (2 * (j + 1) * π / (2 * n + 1) * I) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    have e2 : ζ⁻¹ ^ (j + 1) = exp (-(2 * (j + 1) * π / (2 * n + 1)) * I) := by
      rw [inv_pow, e1, ← exp_neg]; ring_nf
    simp only [f, e1, e2, Complex.sin]
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    congr 1; ring_nf; rw [I_sq]; ring
  have hc : ∀ j ≤ 2 * k, c (2 * k - j) = c j := fun j hj => by
    have : ξ (2 * k - j) = (ξ j)⁻¹ := by simp only [ξ, Nat.sub_sub_self hj, mul_inv, inv_pow, inv_inv]; ring
    simp only [c, this, inv_eq_one, Nat.sub_sub_self hj, Nat.choose_symm hj]
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := 2 * k - j), show (2 * k - j) % 2 = j % 2 by omega]
  obtain ⟨z, hz⟩ : 2 ∣ ∑ r ∈ range (2 * k + 1), c r := by
    rw [show 2 * k + 1 = k + 1 + k by ring, sum_range_add, sum_range_succ, ← sum_range_reflect (fun j => c (k + 1 + j))]
    have : c k = (-1) ^ k * (2 * k).choose k := by simp [c, ξ, h0, show 2 * k - k = k by omega]
    rw [sum_congr rfl fun j hj => show c (k + 1 + (k - 1 - j)) = c j by
      simp at hj; rw [show k + 1 + (k - 1 - j) = 2 * k - j by omega, hc j (by omega)],
      this, ← Nat.centralBinom_eq_two_mul_choose]
    obtain ⟨q, hq⟩ := Nat.two_dvd_centralBinom_of_one_le hk
    exact ⟨∑ j ∈ range k, c j + (-1) ^ k * q, by rw [hq]; push_cast; ring⟩
  refine ⟨(-1) ^ k * z, ?_⟩
  rw [div_eq_iff (by positivity)]
  apply ofReal_injective
  have := h2.symm.trans hT
  rw [← Int.cast_sum, hz] at this
  push_cast at this ⊢
  linear_combination hE + (-1) ^ k / 2 * this
