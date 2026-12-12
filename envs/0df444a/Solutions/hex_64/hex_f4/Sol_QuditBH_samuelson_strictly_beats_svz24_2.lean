-- Prove2me | solution 2 for QuditBH.samuelson_strictly_beats_svz24
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:04:09.67835+00:00
-- url     : https://prove2.me/submissions/416c2af8-2622-4952-9a46-6241c94bd35b

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (K : Nat) (hK : 2 <= K) :
    4 * (K - 1) * (K - 1) * (K + 1) < 9 * (K * (K - 1)) * (K * (K - 1)) := by
  have hm : 0 < (K - 1) * (K - 1) := by
    have h1 : 0 < K - 1 := by omega
    exact Nat.mul_pos h1 h1
  have hbase : 4 * (K + 1) < 9 * (K * K) := by
    have hKK : 2 * K <= K * K := Nat.mul_le_mul_right K hK
    omega
  have hmul : (4 * (K + 1)) * ((K - 1) * (K - 1)) < (9 * (K * K)) * ((K - 1) * (K - 1)) :=
    Nat.mul_lt_mul_of_pos_right hbase hm
  have hlhs : 4 * (K - 1) * (K - 1) * (K + 1) = (4 * (K + 1)) * ((K - 1) * (K - 1)) := by
    rw [Nat.mul_assoc 4 (K - 1) (K - 1)]
    rw [Nat.mul_assoc 4 ((K - 1) * (K - 1)) (K + 1)]
    rw [Nat.mul_comm ((K - 1) * (K - 1)) (K + 1)]
    rw [← Nat.mul_assoc 4 (K + 1)]
  have hrhs : 9 * (K * (K - 1)) * (K * (K - 1)) = (9 * (K * K)) * ((K - 1) * (K - 1)) := by
    have hstep1 : K * (K - 1) * (K * (K - 1)) = (K * K) * ((K - 1) * (K - 1)) := by
      rw [Nat.mul_assoc K (K - 1), ← Nat.mul_assoc (K - 1) K (K - 1)]
      rw [Nat.mul_comm (K - 1) K, Nat.mul_assoc K (K - 1) (K - 1), ← Nat.mul_assoc]
    rw [Nat.mul_assoc 9, hstep1, ← Nat.mul_assoc 9]
  rw [hlhs, hrhs]
  exact hmul
