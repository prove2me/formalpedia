-- Prove2me | solution 1 for WeightedUnionClosed.bernoulli_decay_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:42:26.562717+00:00
-- url     : https://prove2.me/submissions/72eea062-b948-4a72-957c-66670d72d697

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (G M : Nat) :
    (G + M) * G ^ M ≤ G * (G + 1) ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hpow1 : G ^ (m + 1) = G ^ m * G := Nat.pow_succ G m
    have hpow2 : (G + 1) ^ (m + 1) = (G + 1) ^ m * (G + 1) := Nat.pow_succ (G + 1) m
    rw [hpow1, hpow2]
    have hstep1 : (G + (m + 1)) * (G ^ m * G) = (G + m) * G ^ m * G + G ^ m * G := by
      have h1 : G + (m + 1) = (G + m) + 1 := by omega
      rw [h1, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have hstep2 : G * ((G + 1) ^ m * (G + 1)) = G * (G + 1) ^ m * G + G * (G + 1) ^ m := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, ← Nat.mul_assoc]
    have hmon : G ^ m ≤ (G + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ G) m
    have h2 : G ^ m * G ≤ G * (G + 1) ^ m := by
      rw [Nat.mul_comm (G ^ m) G]
      exact Nat.mul_le_mul_left G hmon
    rw [hstep1, hstep2]
    exact Nat.add_le_add (Nat.mul_le_mul_right G ih) h2
