-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a284354
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:20.708706+00:00
-- url     : https://prove2.me/submissions/1ef0ad04-ff15-47be-9f7a-c4619ebb8557

import Mathlib
import Definitions.hex_09.hex_2e.Def_Sublemma_Rem_oeis_a284354

set_option autoImplicit false

open Problem
open PowerSeries

namespace Problem

open PowerSeries

private def tick (f : ℤ → ℤ → Bool) (x y : ℤ) :=
  Nat.testBit 899 ((f x y).toNat + 2 * ((f (x - 1) y).toNat + (f (x + 1) y).toNat +
    (f x (y - 1)).toNat + (f x (y + 1)).toNat))

/-- At odd times only the four orthogonal neighbors are off. -/
private def oddState (x y : ℤ) := decide
  (¬ ((x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1))))

/-- At positive even times only the four diagonal neighbors are off. -/
private def evenState (x y : ℤ) := decide
  (¬ ((x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1)))

private theorem cycle : tick (state 0) = oddState ∧
    tick oddState = evenState ∧ tick evenState = oddState := by
  refine ⟨?_, ?_, ?_⟩ <;> funext x y
  all_goals
    simp only [tick, state, oddState, evenState, Bool.toNat, Bool.cond_eq_ite, decide_eq_true_eq]
    split_ifs <;> (first | apply true_eq_decide_iff.mpr | apply false_eq_decide_iff.mpr) <;> omega

private theorem pattern (m : ℕ) :
    state (2 * m + 1) = oddState ∧ state (2 * m + 2) = evenState := by
  have step {t : ℕ} {f : ℤ → ℤ → Bool} (h : state t = f) :
      state (t + 1) = tick f := congrArg tick h
  induction m with
  | zero => exact ⟨cycle.1, (step (t := 1) cycle.1).trans cycle.2.1⟩
  | succ m ih =>
    have h := (step ih.2).trans cycle.2.2
    exact ⟨h, (step h).trans cycle.2.1⟩

private theorem geom (n : ℕ) :
    (∑ j ∈ Finset.range n, 2 ^ (n - 1 - j)) + 1 = 2 ^ n := by
  rw [Finset.sum_range_reflect (fun j => 2 ^ j), Nat.geomSum_eq (by decide)]
  simp only [Nat.reduceSub, Nat.div_one]
  have := Nat.one_le_two_pow (n := n)
  omega

private theorem even (n : ℕ) (h : n % 2 = 0) : 4 * (a n : ℤ) = 2 ^ (n + 3) - 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 2 := ⟨n / 2 - 1, by omega⟩
  let n := 2 * m + 2
  have H : a n + 1 = 2 ^ (n + 1) := by
    simpa [n, a, (pattern m).2, evenState] using geom (n + 1)
  have E : (a n : ℤ) + 1 = 2 ^ (n + 1) := by exact_mod_cast H
  change 4 * (a n : ℤ) = 2 ^ (n + 1 + 2) - 4
  rw [pow_add]
  linear_combination 4 * E

private theorem odd (n : ℕ) (h : n % 2 = 1) : 4 * (a n : ℤ) = 3 * 2 ^ (n + 1) - 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  let k := 2 * m
  have H : a (k + 1) + 1 = 3 * 2 ^ k := by
    unfold a
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have on (x : ℕ) : ((x : ℤ) + 1 ≠ 0 ∧ (x : ℤ) + 1 + 1 ≠ -1) := by omega
    simp [k, (pattern m).1, oddState, Nat.add_sub_add_right, pow_succ, on]
    have := geom k
    simp [k, Nat.sub_sub, Nat.add_comm 1] at this
    omega
  have E : (a (k + 1) : ℤ) + 1 = 3 * 2 ^ k := by exact_mod_cast H
  change 4 * (a (k + 1) : ℤ) = 3 * 2 ^ (k + 2) - 4
  rw [pow_add]
  linear_combination 4 * E

private theorem recurrence (n : ℕ) (hn : 2 < n) :
    (a n : ℤ) = a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  change (a (k + 3) : ℤ) = a (k + 2) + 4 * a (k + 1) - 4 * a k
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h₀ := even k h
    have h₁ := odd (k + 1) (by omega)
    have h₂ := even (k + 2) (by omega)
    have h₃ := odd (k + 3) (by omega)
    simp only [pow_add] at *
    linarith
  · have h₀ := odd k h
    have h₁ := even (k + 1) (by omega)
    have h₂ := odd (k + 2) (by omega)
    have h₃ := even (k + 3) (by omega)
    simp only [pow_add] at *
    linarith

private theorem gf : mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X)) =
    (1 + X + X ^ 2 : PowerSeries ℤ) := by
  set A : PowerSeries ℤ := mk (fun n => (a n : ℤ)) with hA
  have h4 : (C (4 : ℤ) : PowerSeries ℤ) = 4 := map_ofNat C 4
  have hD : A * ((1 - X) * (1 - 2 * X) * (1 + 2 * X)) =
      A - A * X ^ 1 - C 4 * (A * X ^ 2) + C 4 * (A * X ^ 3) := by rw [h4]; ring
  have hN : (1 + X + X ^ 2 : PowerSeries ℤ) = 1 + X ^ 1 + X ^ 2 := by ring
  rw [hD, hN]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_one,
    coeff_X_pow]
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> decide
  · have r := recurrence n (by omega)
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, if_true,
      show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, if_false]
    linear_combination r

end Problem

open Problem in
theorem solution :
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X)) =
      (1 + X + X ^ 2 : PowerSeries ℤ) ∧
    (∀ n : ℕ, n % 2 = 0 → 4 * (a n : ℤ) = 2 ^ (n + 3) - 4) ∧
    (∀ n : ℕ, n % 2 = 1 → 4 * (a n : ℤ) = 3 * 2 ^ (n + 1) - 4) ∧
    (∀ n : ℕ, 2 < n → (a n : ℤ) = a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3)) := ⟨gf, even, odd, recurrence⟩
