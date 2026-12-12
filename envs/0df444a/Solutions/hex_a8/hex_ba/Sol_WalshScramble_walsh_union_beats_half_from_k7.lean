-- Prove2me | solution 1 for WalshScramble.walsh_union_beats_half_from_k7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:40:35.562715+00:00
-- url     : https://prove2.me/submissions/4f2ad012-24ca-42ef-bc57-53a854cfa2d2

import Mathlib
import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem binom_eq_choose' : ∀ n k : Nat, binom n k = n.choose k
  | _, 0 => by simp [binom]
  | 0, k + 1 => by simp [binom]
  | n + 1, k + 1 => by
    rw [binom, binom_eq_choose' n k, binom_eq_choose' n (k+1), Nat.choose_succ_succ]

theorem sharp31 (m : Nat) (hm : 3 ≤ m) :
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

theorem growth (k : ℕ) (hk : 7 ≤ k) : 40 * (k*k) < 31 * 2^(k-1) + 9 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 2^(n+1-1) = 2 * 2^(n-1) := by
      rw [show n+1-1 = (n-1)+1 by omega, pow_succ]; ring
    rw [this]; nlinarith

theorem solution (k : Nat) (hk : 7 ≤ k) :
    k * binom (2 ^ k) (2 ^ (k - 1)) < 2 ^ (2 ^ k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h2 : 2^(j+1) = 2 * 2^j := by ring
  have hj : 3 ≤ 2^j := by
    calc 3 ≤ 2^2 := by norm_num
      _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs := sharp31 (2^j) hj
  have gr := growth (j+1) hk
  simp only [Nat.add_sub_cancel] at gr
  rw [h2, binom_eq_choose'] 
  set m := 2^j with hm
  set C := (2*m).choose m
  set K := j+1
  have hp : 2 ^ (2*m - 1) * 2 = 4^m := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_succ]; congr 1; omega
  have h16 : 4 ^ (2*m) = 4^m * 4^m := by rw [two_mul, pow_add]
  by_contra hc
  rw [not_lt] at hc
  have h3 : 4^m ≤ 2 * (K * C) := by omega
  have h4 : 4^m * 4^m ≤ 4 * (K*C) * (K*C) := by
    have := Nat.mul_le_mul h3 h3
    nlinarith [this]
  rw [binom_eq_choose'] at hs
  have h5 : 4 * (K*C)*(K*C) * (31*m+9) ≤ 4 * (K*K) * 10 * 4^(2*m) := by
    have := Nat.mul_le_mul_left (4*(K*K)) hs
    calc 4 * (K*C)*(K*C) * (31*m+9) = 4*(K*K) * (C*C*(31*m+9)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h6 : 4 * (K*K) * 10 * 4^(2*m) < (31*m+9) * 4^(2*m) := by
    have : 0 < 4^(2*m) := by positivity
    nlinarith
  have h7 : 4^(2*m) * (31*m+9) ≤ 4 * (K*C)*(K*C) * (31*m+9) := by
    rw [h16]; exact Nat.mul_le_mul_right _ h4
  nlinarith
