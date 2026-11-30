-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.miss_events_neg_dep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:47:45.540448+00:00
-- url     : https://prove2.me/submissions/594f0672-a898-4d85-aa98-2ad7c8866fec

import Mathlib

set_option autoImplicit false

theorem solution (N w w' m : ℕ) (hN : w + w' ≤ N) :
    (N - w - w').choose m * N.choose m ≤ (N - w).choose m * (N - w').choose m := by
  rcases lt_or_ge (N - w - w') m with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt hlt]; simp
  have key : (N - w - w').descFactorial m * N.descFactorial m ≤
      (N - w).descFactorial m * (N - w').descFactorial m := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun i _ => Nat.zero_le _)
    intro i hi
    have hi' := Finset.mem_range.mp hi
    -- with x = N - i: (x - w - w') x ≤ (x - w)(x - w')
    obtain ⟨x, hx⟩ : ∃ x, N - i = x := ⟨_, rfl⟩
    have e1 : N - w - w' - i = x - w - w' := by omega
    have e2 : N - w - i = x - w := by omega
    have e3 : N - w' - i = x - w' := by omega
    rw [e1, e2, e3, hx]
    obtain ⟨y, hy⟩ : ∃ y, x = y + w + w' := ⟨x - w - w', by omega⟩
    rw [hy, show y + w + w' - w - w' = y by omega, show y + w + w' - w = y + w' by omega,
      show y + w + w' - w' = y + w by omega]
    nlinarith
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at key
  have hf : 0 < m.factorial * m.factorial := by positivity
  have : (N - w - w').choose m * N.choose m * (m.factorial * m.factorial) ≤
      (N - w).choose m * (N - w').choose m * (m.factorial * m.factorial) := by
    calc (N - w - w').choose m * N.choose m * (m.factorial * m.factorial)
        = m.factorial * (N - w - w').choose m * (m.factorial * N.choose m) := by ring
      _ ≤ m.factorial * (N - w).choose m * (m.factorial * (N - w').choose m) := key
      _ = (N - w).choose m * (N - w').choose m * (m.factorial * m.factorial) := by ring
  exact Nat.le_of_mul_le_mul_right this hf
