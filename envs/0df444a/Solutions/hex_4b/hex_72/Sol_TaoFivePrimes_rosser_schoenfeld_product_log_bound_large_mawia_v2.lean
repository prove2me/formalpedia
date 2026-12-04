-- Prove2me | solution 1 for TaoFivePrimes.rosser_schoenfeld_product_log_bound_large_mawia_v2
-- status  : ACCEPTED   (prove)
-- author  : @go6602
-- created : 2026-12-04T06:55:13.714575+00:00
-- url     : https://prove2.me/submissions/09bdc5a9-20e1-4bf6-8f15-17d145d11686

import Mathlib
import Theorems.hex_d6.hex_48.Thm_TaoFivePrimes_reciprocal_prime_sum_upper_bound_strict
import Theorems.hex_c1.hex_0a.Thm_TaoFivePrimes_mertens_tail_le_partial_sum

set_option autoImplicit false

theorem solution (x : Real) (hx : 10 ^ 8 <= x) :
    (Finset.sum (Nat.primesLE (Nat.floor x)) (fun p => Real.log ((p : Real) / ((p : Real) - 1)))) <
      Real.eulerMascheroniConstant + Real.log (Real.log x) +
        Real.log (1 + 1 / (2 * (Real.log x) ^ 2)) := by
  have h1 := TaoFivePrimes.reciprocal_prime_sum_upper_bound_strict x hx
  have h2 := TaoFivePrimes.mertens_tail_le_partial_sum x
  have hterm : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      Real.log ((p : ℝ) / ((p : ℝ) - 1)) =
        1 / (p : ℝ) - (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := by
    intro p hp
    have hprime : Nat.Prime p := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hfrac : (1 : ℝ) - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
      field_simp [hp_pos.ne']
    rw [hfrac, Real.log_div hp_pos.ne' hp1_pos.ne', Real.log_div hp1_pos.ne' hp_pos.ne']
    ring
  have hsum : (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log ((p : ℝ) / ((p : ℝ) - 1))) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) -
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hterm
  linarith
