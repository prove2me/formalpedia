-- Prove2me | solution 1 for UnionClosedWojcik.subcube_ratio_transition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:11:47.69792+00:00
-- url     : https://prove2.me/submissions/66cf647e-9d5f-49a2-9b5a-6493a5035100

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik in
theorem solution (r t : Nat) :
    subcubeNum2 r (t + 1) * (2 ^ t + 1) ≤ subcubeNum2 r t * (2 ^ (t + 1) + 1) ↔
      2 ^ (t + 1) + t + 2 ≤ 2 * r := by
  unfold subcubeNum2
  have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  rw [hpow]
  generalize 2 ^ t = P at hpos ⊢
  have hL : (2 * r + (t + 1) * (2 * P)) * (P + 1) =
      2 * r * P + 2 * r + 2 * t * P * P + 2 * P * P + 2 * t * P + 2 * P := by
    have e0 : (t + 1) * (2 * P) = 2 * t * P + 2 * P := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm t 2]
    rw [e0, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one,
        Nat.mul_add, Nat.mul_one]
    omega
  have hR : (2 * r + t * P) * (2 * P + 1) =
      4 * r * P + 2 * r + 2 * t * P * P + t * P := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
    have e1 : 2 * r * (2 * P) = 4 * r * P := by
      calc 2 * r * (2 * P) = 2 * (r * (2 * P)) := Nat.mul_assoc 2 r (2 * P)
        _ = 2 * (2 * (r * P)) := by rw [Nat.mul_left_comm r 2 P]
        _ = 4 * (r * P) := by rw [← Nat.mul_assoc]
        _ = 4 * r * P := (Nat.mul_assoc 4 r P).symm
    have e2 : t * P * (2 * P) = 2 * t * P * P := by
      calc t * P * (2 * P) = t * (P * (2 * P)) := Nat.mul_assoc t P (2 * P)
        _ = t * (2 * (P * P)) := by rw [Nat.mul_left_comm P 2 P]
        _ = 2 * (t * (P * P)) := Nat.mul_left_comm t 2 (P * P)
        _ = 2 * (t * P * P) := by rw [Nat.mul_assoc t P P]
        _ = 2 * t * P * P := by rw [← Nat.mul_assoc 2 (t * P) P, ← Nat.mul_assoc 2 t P]
    omega
  rw [hL, hR]
  have h2tP : 2 * t * P = t * P + t * P := by
    have : 2 * t = t + t := by omega
    rw [this, Nat.add_mul]
  have hfact : (2 * P + t + 2) * P + t * P = 2 * P * P + 2 * t * P + 2 * P := by
    rw [Nat.add_mul, Nat.add_mul]; omega
  have h4r : 4 * r * P = 2 * r * P + (2 * r) * P := by
    have : 4 * r = 2 * r + 2 * r := by omega
    rw [this, Nat.add_mul]
  constructor
  · intro hle
    have hmul : (2 * P + t + 2) * P ≤ (2 * r) * P := by omega
    exact Nat.le_of_mul_le_mul_right hmul hpos
  · intro hge
    have hmul : (2 * P + t + 2) * P ≤ (2 * r) * P := Nat.mul_le_mul_right P hge
    omega
