-- Prove2me | solution 1 for Auto.aux_descFactorial_le_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T13:54:44.65347+00:00
-- url     : https://prove2.me/submissions/2b6a567d-f1bb-4cbb-8c98-536ca3f07824

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution (m q : ℕ) :
    m.descFactorial q ≤ 2 ^ (m + q ^ 2) := by
  have hp (a : ℕ) : a + 1 ≤ 2 ^ a := by
    induction a with
    | zero => decide
    | succ a ih =>
      rw [pow_succ]
      omega
  have hf (k : ℕ) : m.descFactorial k ≤ m ^ k := by
    induction k with
    | zero => simp [Nat.descFactorial]
    | succ k ih =>
      simpa [Nat.descFactorial, pow_succ, Nat.mul_comm] using
        (Nat.mul_le_mul (Nat.sub_le m k) ih)
  let d := m / (q + 1)
  have hdiv : m % (q + 1) + (q + 1) * d = m := Nat.mod_add_div m (q + 1)
  have hr : m % (q + 1) < q + 1 := Nat.mod_lt _ (Nat.succ_pos q)
  have hm : m ≤ 2 ^ (q + d) := by
    calc
      m ≤ (q + 1) * (d + 1) := by
        rw [mul_add, mul_one]
        omega
      _ ≤ 2 ^ q * 2 ^ d := Nat.mul_le_mul (hp q) (hp d)
      _ = 2 ^ (q + d) := (pow_add (2 : ℕ) q d).symm
  have he : (q + d) * q ≤ m + q ^ 2 := by
    have hqd : q * d ≤ m := by
      calc
        q * d ≤ (q + 1) * d := Nat.mul_le_mul (Nat.le_succ q) (Nat.le_refl d)
        _ ≤ m % (q + 1) + (q + 1) * d := Nat.le_add_left _ _
        _ = m := hdiv
    calc
      (q + d) * q = q * d + q ^ 2 := by ring
      _ ≤ m + q ^ 2 := Nat.add_le_add_right hqd _
  calc
    m.descFactorial q ≤ m ^ q := hf q
    _ ≤ (2 ^ (q + d)) ^ q := Nat.pow_le_pow_left hm _
    _ = 2 ^ ((q + d) * q) := (pow_mul (2 : ℕ) (q + d) q).symm
    _ ≤ 2 ^ (m + q ^ 2) := Nat.pow_le_pow_right (by decide) he
