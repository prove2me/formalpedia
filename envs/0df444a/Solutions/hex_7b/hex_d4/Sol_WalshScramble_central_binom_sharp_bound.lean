-- Prove2me | solution 1 for WalshScramble.central_binom_sharp_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:38:23.8827+00:00
-- url     : https://prove2.me/submissions/23355eaa-31d2-4489-ba1d-c35a94d39eb1

import Mathlib
import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem binom_eq_choose' : ∀ n k : Nat, binom n k = n.choose k
  | _, 0 => by simp [binom]
  | 0, k + 1 => by simp [binom]
  | n + 1, k + 1 => by
    rw [binom, binom_eq_choose' n k, binom_eq_choose' n (k+1), Nat.choose_succ_succ]

theorem solution (m : Nat) :
    binom (2 * m) m * binom (2 * m) m * (3 * m + 1) ≤ 4 ^ (2 * m) := by
  rw [binom_eq_choose']
  have key : ∀ n : ℕ, (n.centralBinom) * n.centralBinom * (3 * n + 1) ≤ 4 ^ (2 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h := Nat.succ_mul_centralBinom_succ k
      have e : 4 ^ (2 * (k+1)) = 16 * 4 ^ (2*k) := by ring
      rw [e]
      set A := (k+1).centralBinom
      set B := k.centralBinom
      set N := 4 ^ (2*k)
      have hsq : A * A * ((k+1)*(k+1)) = 4 * ((2*k+1)*(2*k+1)) * (B*B) := by
        have : ((k+1)*A) * ((k+1)*A) = (2*(2*k+1)*B) * (2*(2*k+1)*B) := by rw [h]
        nlinarith [this]
      have hpos : 0 < (k+1)*(k+1)*(3*k+1) := by positivity
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      have h1 : B*B*(3*k+1) ≤ N := ih
      have h2 : (2*k+1)*(2*k+1)*(3*k+4) ≤ 4*((k+1)*(k+1)*(3*k+1)) := by nlinarith
      calc A*A*(3*(k+1)+1) * ((k+1)*(k+1)*(3*k+1)) = (A*A*((k+1)*(k+1))) * ((3*k+4)*(3*k+1)) := by ring
        _ = 4 * ((2*k+1)*(2*k+1)*(3*k+4)) * (B*B*(3*k+1)) := by rw [hsq]; ring
        _ ≤ 4 * (4*((k+1)*(k+1)*(3*k+1))) * N := by gcongr
        _ = 16 * N * ((k+1)*(k+1)*(3*k+1)) := by ring
  have := key m
  rw [Nat.centralBinom_eq_two_mul_choose] at this
  exact this
