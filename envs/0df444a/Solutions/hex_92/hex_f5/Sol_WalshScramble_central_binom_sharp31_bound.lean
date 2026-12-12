-- Prove2me | solution 1 for WalshScramble.central_binom_sharp31_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:39:32.60437+00:00
-- url     : https://prove2.me/submissions/aba4a158-417d-48cf-a2be-9d4bb8d6bf5a

import Mathlib
import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem binom_eq_choose' : ∀ n k : Nat, binom n k = n.choose k
  | _, 0 => by simp [binom]
  | 0, k + 1 => by simp [binom]
  | n + 1, k + 1 => by
    rw [binom, binom_eq_choose' n k, binom_eq_choose' n (k+1), Nat.choose_succ_succ]

theorem solution (m : Nat) (hm : 3 ≤ m) :
    binom (2 * m) m * binom (2 * m) m * (31 * m + 9) ≤ 10 * 4 ^ (2 * m) := by
  rw [binom_eq_choose', ← Nat.centralBinom_eq_two_mul_choose]
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have e : 4 ^ (2 * (k+1)) = 16 * 4 ^ (2*k) := by ring
    rw [e]
    set A := (k+1).centralBinom
    set B := k.centralBinom
    set N := 4 ^ (2*k)
    have hsq : A * A * ((k+1)*(k+1)) = 4 * ((2*k+1)*(2*k+1)) * (B*B) := by
      have : ((k+1)*A) * ((k+1)*A) = (2*(2*k+1)*B) * (2*(2*k+1)*B) := by rw [h]
      nlinarith [this]
    have hpos : 0 < (k+1)*(k+1)*(31*k+9) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have h2 : (2*k+1)*(2*k+1)*(31*(k+1)+9) ≤ 4*((k+1)*(k+1)*(31*k+9)) := by nlinarith
    calc A*A*(31*(k+1)+9) * ((k+1)*(k+1)*(31*k+9)) = (A*A*((k+1)*(k+1))) * ((31*(k+1)+9)*(31*k+9)) := by ring
      _ = 4 * ((2*k+1)*(2*k+1)*(31*(k+1)+9)) * (B*B*(31*k+9)) := by rw [hsq]; ring
      _ ≤ 4 * (4*((k+1)*(k+1)*(31*k+9))) * (10*N) := by gcongr
      _ = 10 * (16 * N) * ((k+1)*(k+1)*(31*k+9)) := by ring
