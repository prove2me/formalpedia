-- Prove2me | solution 1 for OnlineCombOpt.Exp2LB.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:09:13.000815+00:00
-- url     : https://prove2.me/submissions/5bbdfaf6-5f97-4d12-8bca-3a64b2ce9e56

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

private lemma binomial_second_moment (k : ℕ) (c : ℝ) :
    (∑ i ∈ range (k + 1), (i : ℝ)^2 * (k.choose i : ℝ)^2 * c^i) =
    c * ∑ i ∈ range (k + 1), ((k : ℝ) - i)^2 * (k.choose i : ℝ)^2 * c^i := by
  have step (i : ℕ) (hi : i ≤ k) :
      ((i + 1 : ℕ) : ℝ)^2 * (k.choose (i + 1) : ℝ)^2 * c^(i + 1) =
      c * (((k : ℝ) - i)^2 * (k.choose i : ℝ)^2 * c^i) := by
    have hb : (k.choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
        (k.choose i : ℝ) * ((k : ℝ) - i) := by
      exact_mod_cast Nat.choose_succ_right_eq k i
    push_cast
    rw [pow_succ]
    calc
      ((i : ℝ) + 1)^2 * (k.choose (i + 1) : ℝ)^2 * (c^i * c) =
          ((k.choose (i + 1) : ℝ) * ((i : ℝ) + 1))^2 * c^i * c := by ring
      _ = ((k.choose i : ℝ) * ((k : ℝ) - i))^2 * c^i * c := by rw [hb]
      _ = c * (((k : ℝ) - i)^2 * (k.choose i : ℝ)^2 * c^i) := by ring
  calc
    (∑ i ∈ range (k + 1), (i : ℝ)^2 * (k.choose i : ℝ)^2 * c^i) =
        ∑ i ∈ range k, ((i + 1 : ℕ) : ℝ)^2 * (k.choose (i + 1) : ℝ)^2 * c^(i + 1) := by
      rw [sum_range_succ']
      simp
    _ = ∑ i ∈ range k, c * (((k : ℝ) - i)^2 * (k.choose i : ℝ)^2 * c^i) := by
      apply sum_congr rfl
      intro i hi
      exact step i (Nat.le_of_lt (mem_range.mp hi))
    _ = c * ∑ i ∈ range k, ((k : ℝ) - i)^2 * (k.choose i : ℝ)^2 * c^i := by
      rw [mul_sum]
    _ = c * ∑ i ∈ range (k + 1), ((k : ℝ) - i)^2 * (k.choose i : ℝ)^2 * c^i := by
      rw [sum_range_succ]
      simp

theorem solution (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    (1 / 3 : ℝ) ≤
      (∑ i ∈ range (k + 1), (1 - (i : ℝ) / k) * ((k.choose i : ℕ) : ℝ)^2 * c^i) /
        (∑ i ∈ range (k + 1), ((k.choose i : ℕ) : ℝ)^2 * c^i) := by
  have hc : 0 ≤ c := by linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  let w : ℕ → ℝ := fun i => (k.choose i : ℝ)^2 * c^i
  let S : ℝ := ∑ i ∈ range (k + 1), w i
  let I : ℝ := ∑ i ∈ range (k + 1), (i : ℝ) * w i
  let J : ℝ := ∑ i ∈ range (k + 1), (i : ℝ)^2 * w i
  let K : ℝ := ∑ i ∈ range (k + 1), ((k : ℝ) - i)^2 * w i
  have hw (i : ℕ) : 0 ≤ w i := mul_nonneg (sq_nonneg _) (pow_nonneg hc _)
  have hS : 0 < S := by
    have hterm : w 0 ≤ S := single_le_sum (fun i _ => hw i) (by simp)
    have hw0 : w 0 = 1 := by simp [w]
    linarith
  have hK : 0 ≤ K := sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hw i))
  have hmoment : J = c * K := by
    simpa [J, K, w, mul_assoc] using binomial_second_moment k c
  have hJle : J ≤ (k : ℝ) * I := by
    dsimp [J, I]
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hik : (i : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hi))
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hsq : (i : ℝ)^2 ≤ (k : ℝ) * i := by nlinarith
    calc
      (i : ℝ)^2 * w i ≤ ((k : ℝ) * i) * w i := mul_le_mul_of_nonneg_right hsq (hw i)
      _ = (k : ℝ) * ((i : ℝ) * w i) := by ring
  have hKformula : K = (k : ℝ)^2 * S - 2 * (k : ℝ) * I + J := by
    dsimp [K, S, I, J]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  have hJbound : J ≤ 2 * K := by rw [hmoment]; exact mul_le_mul_of_nonneg_right hc2 hK
  have hmean : 3 * I ≤ 2 * (k : ℝ) * S := by
    have hscaled : (k : ℝ) * (3 * I) ≤ (k : ℝ) * (2 * (k : ℝ) * S) := by
      nlinarith [hJbound, hKformula, hJle]
    exact (mul_le_mul_iff_right₀ hkpos).mp hscaled
  have hnum :
      (∑ i ∈ range (k + 1), (1 - (i : ℝ) / k) * (k.choose i : ℝ)^2 * c^i) =
        S - I / k := by
    dsimp [S, I, w]
    rw [sum_div, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [hnum]
  change (1 / 3 : ℝ) ≤ (S - I / (k : ℝ)) / S
  apply (le_div_iff₀ hS).2
  have hdiv : I / (k : ℝ) ≤ 2 * S / 3 := by
    apply (div_le_iff₀ hkpos).2
    nlinarith [hmean]
  linarith
