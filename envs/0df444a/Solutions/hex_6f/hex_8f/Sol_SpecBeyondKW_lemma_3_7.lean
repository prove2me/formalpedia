-- Prove2me | solution 1 for SpecBeyondKW.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:47:19.70456+00:00
-- url     : https://prove2.me/submissions/97e9235d-424a-4447-a9cf-e4cb6bb44c60

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution (n k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ x ∈ Finset.range (n + 1),
        (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) * (x.descFactorial k : ℝ) =
      (n.descFactorial k : ℝ) * p ^ k := by
  induction k generalizing n with
  | zero =>
      simp only [Nat.descFactorial_zero, Nat.cast_one, mul_one, pow_zero]
      calc
        ∑ x ∈ Finset.range (n + 1),
            (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) =
            (p + (1 - p)) ^ n := by
          rw [add_pow]
          apply Finset.sum_congr rfl
          intro x hx
          ring
        _ = 1 := by simp
  | succ k ih =>
      cases n with
      | zero => simp
      | succ n =>
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero, add_zero]
          have hchoose (x : ℕ) :
              ((n + 1).choose (x + 1) : ℝ) * (x + 1 : ℝ) =
                (n + 1 : ℝ) * (n.choose x : ℝ) := by
            have h := congrArg (fun z : ℕ => (z : ℝ)) (Nat.add_one_mul_choose_eq n x)
            simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h.symm
          calc
            ∑ x ∈ Finset.range (n + 1),
                ((n + 1).choose (x + 1) : ℝ) * p ^ (x + 1) *
                  (1 - p) ^ (n + 1 - (x + 1)) * ((x + 1).descFactorial (k + 1) : ℝ) =
                ((n + 1 : ℝ) * p) *
                  (∑ x ∈ Finset.range (n + 1),
                    (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) *
                      (x.descFactorial k : ℝ)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x hx
              rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
                Nat.add_sub_add_right, pow_succ]
              calc
                ((n + 1).choose (x + 1) : ℝ) * (p ^ x * p) * (1 - p) ^ (n - x) *
                    ((x + 1) * (x.descFactorial k : ℝ)) =
                    (((n + 1).choose (x + 1) : ℝ) * (x + 1)) *
                      (p * p ^ x * (1 - p) ^ (n - x) * (x.descFactorial k : ℝ)) := by ring
                _ = _ := by rw [hchoose]; ring
            _ = ((n + 1 : ℝ) * p) * ((n.descFactorial k : ℝ) * p ^ k) := by
              rw [ih n]
            _ = ((n + 1).descFactorial (k + 1) : ℝ) * p ^ (k + 1) := by
              rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
                pow_succ]
              ring
