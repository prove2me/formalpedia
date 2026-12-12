-- Prove2me | solution 1 for WalshScramble.trinomial_slice_sq_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:39:10.775668+00:00
-- url     : https://prove2.me/submissions/baf51f11-a99f-47b3-808f-e1bf2788b1d7

import Mathlib
import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem binom_eq_choose' : ∀ n k : Nat, binom n k = n.choose k
  | _, 0 => by simp [binom]
  | 0, k + 1 => by simp [binom]
  | n + 1, k + 1 => by
    rw [binom, binom_eq_choose' n k, binom_eq_choose' n (k+1), Nat.choose_succ_succ]

theorem key : ∀ n : ℕ, (n.centralBinom) * n.centralBinom * (3 * n + 1) ≤ 4 ^ (2 * n) := by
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

theorem solution (s : Nat) :
    trinomialSliceNum s * trinomialSliceNum s * (3 * (s + 1)) ≤ 8 * 4 ^ s := by
  unfold trinomialSliceNum
  rcases Nat.even_or_odd' s with ⟨m, rfl | rfl⟩
  · have h := key m
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    have e1 : (2*m) % 2 = 0 := by omega
    have e2 : 2*m/2 = m := by omega
    rw [if_pos e1, e2, binom_eq_choose', show 4 ^ (2*m) = 4^(2*m) from rfl]
    nlinarith [h, Nat.zero_le ((2*m).choose m * (2*m).choose m)]
  · have h := key (m+1)
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    have e1 : ¬ (2*m+1) % 2 = 0 := by omega
    have e2 : (2*m+1)/2 = m := by omega
    rw [if_neg e1, e2, binom_eq_choose']
    have h3 : (2*(m+1)).choose (m+1) = 2 * (2*m+1).choose m := by
      rw [show 2*(m+1) = (2*m+1)+1 by ring, Nat.choose_succ_succ]
      have h3 : (2*m+1).choose (m+1) = (2*m+1).choose m := by
        rw [← Nat.choose_symm_of_eq_add (n := 2*m+1) (a := m+1) (b := m)]; omega
      rw [h3]; ring
    rw [h3] at h
    have e3 : 4 ^ (2*(m+1)) = 16 * 4^(2*m) := by ring
    have e4 : 4 ^ (2*m+1) = 4 * 4^(2*m) := by ring
    rw [e3] at h
    rw [e4]
    nlinarith [h]
