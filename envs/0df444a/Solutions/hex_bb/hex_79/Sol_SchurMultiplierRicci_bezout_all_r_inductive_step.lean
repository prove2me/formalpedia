-- Prove2me | solution 1 for SchurMultiplierRicci.bezout_all_r_inductive_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:07:18.388934+00:00
-- url     : https://prove2.me/submissions/1faed823-cfd5-448a-b7ae-650f2351d26f

theorem solution (k degX degSum : Nat) (hk : 1 ≤ k)
    (hbez : degSum ≤ 2 * degX) :
    2 ^ (k - 1) * degSum ≤ 2 ^ k * degX ∧ 2 ^ 1 * 3 = 6 := by
  constructor
  · have hmul : 2 ^ (k - 1) * degSum ≤ 2 ^ (k - 1) * (2 * degX) :=
      Nat.mul_le_mul_left (2 ^ (k - 1)) hbez
    have hpow : 2 ^ (k - 1) * 2 = 2 ^ k := by
      cases k with
      | zero => omega
      | succ m =>
        simp [Nat.pow_succ]
    have hassoc : 2 ^ (k - 1) * (2 * degX) = 2 ^ k * degX := by
      rw [← Nat.mul_assoc, hpow]
    omega
  · decide
