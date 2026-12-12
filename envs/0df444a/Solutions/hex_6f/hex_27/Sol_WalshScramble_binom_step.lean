-- Prove2me | solution 1 for WalshScramble.binom_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:35:55.937829+00:00
-- url     : https://prove2.me/submissions/a51f2c0e-3393-45dd-a33d-dd4094cd2846

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  have h0 : ∀ m, binom m 0 = 1 := by intro m; cases m <;> simp [binom]
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [binom]
    | succ k =>
      have : binom 0 (k+1) = 0 := by simp [binom]
      have h2 : binom 1 (k+2) = 0 := by
        simp [binom]
      simp [h2, this]
  | succ n ih =>
    cases k with
    | zero =>
      have e : binom (n+2) 1 = binom (n+1) 0 + binom (n+1) 1 := rfl
      have f : binom (n+1) 1 = binom n 0 + binom n 1 := rfl
      have a := ih 0
      have g : binom (n+1+1) (0+1) = binom (n+2) 1 := rfl
      rw [g, e, f, h0, h0]
      rw [f, h0] at a
      omega
    | succ k =>
      have e1 : binom (n+2) (k+2) = binom (n+1) (k+1) + binom (n+1) (k+2) := rfl
      have e2 : binom (n+1) (k+1) = binom n k + binom n (k+1) := rfl
      have a := ih k
      have b := ih (k+1)
      rw [e1]
      rw [e2] at a ⊢
      rw [Nat.mul_add, Nat.add_mul] at a
      have : (k + 1 + 1) * binom (n + 1) (k + 1 + 1) = (n + 1) * binom n (k + 1) := b
      show (k+1+1) * (binom n k + binom n (k+1) + binom (n+1) (k+2)) = _
      rw [Nat.mul_add, this, Nat.add_mul (k+1) 1 (binom n k + binom n (k+1)), Nat.mul_add (n+1+1)]
      rw [Nat.mul_add (k+1)] at *
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at *
      omega
