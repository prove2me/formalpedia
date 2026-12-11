-- Prove2me | solution 1 for SchattenCrouzeix.odd_schatten_parity_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:46:00.2033+00:00
-- url     : https://prove2.me/submissions/6f1d52e9-9f4a-4814-b4e5-5aa8c9f612b5

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem solution (m q : Nat) (hq : 2 ≤ q) :
    m * 2 ^ q + 1 < (2 * m + 1) * 2 ^ (q - 1) := by
  have hq_eq : q = (q - 1) + 1 := by omega
  have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
    conv => lhs; rw [hq_eq, Nat.pow_succ]
    exact Nat.mul_comm (2 ^ (q - 1)) 2
  have hge2 : 2 ≤ 2 ^ (q - 1) := by
    have h1 : 1 ≤ q - 1 := by omega
    have h2 : 2 ^ 1 ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by omega) h1
    omega
  rw [hpow]
  have hlhs : m * (2 * 2 ^ (q - 1)) = 2 * m * 2 ^ (q - 1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm m 2]
  have hrhs : (2 * m + 1) * 2 ^ (q - 1) = 2 * m * 2 ^ (q - 1) + 2 ^ (q - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hlhs, hrhs]
  omega
