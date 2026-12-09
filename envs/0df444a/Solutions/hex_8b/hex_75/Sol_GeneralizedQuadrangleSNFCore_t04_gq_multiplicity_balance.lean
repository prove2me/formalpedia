-- Prove2me | solution 1 for GeneralizedQuadrangleSNFCore.t04_gq_multiplicity_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:46:24.299125+00:00
-- url     : https://prove2.me/submissions/64dc8b1f-f2e2-4dde-8ac6-e7f4189599ab

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem solution (s t : Nat) :
    (s + t) + s * t * (s + 1) * (t + 1) + s * s * (s * t + 1)
      = (s + t) * gqOrder s t := by
  unfold gqOrder
  have ha : s * t * s = s * s * t := by
    rw [Nat.mul_assoc, Nat.mul_comm t s, ← Nat.mul_assoc]
  have hm : s * t * (s + 1) * (t + 1)
      = s * s * t * t + s * s * t + s * t * t + s * t := by
    have p0 : s * t * (s + 1) = s * s * t + s * t := by
      rw [Nat.mul_add, Nat.mul_one, ha]
    rw [p0, Nat.mul_add, Nat.mul_one, Nat.add_mul]
    omega
  have hb : s * s * (s * t) = s * s * t * s := by
    calc s * s * (s * t) = (s * s * s) * t := (Nat.mul_assoc (s * s) s t).symm
      _ = (s * (s * s)) * t := by rw [← Nat.mul_assoc s s s]
      _ = (s * s * t) * s := by
          rw [Nat.mul_comm s (s * s), Nat.mul_assoc (s * s) s t, Nat.mul_comm s t, ← Nat.mul_assoc (s * s) t s]
  have hq : s * s * (s * t + 1) = s * s * t * s + s * s := by
    rw [Nat.mul_add, Nat.mul_one, hb]
  have hr : (s + t) * ((s + 1) * (s * t + 1))
      = s * s * t * s + s * s * t * t + s * s * t + s * t * t + s * s + s * t + s + t := by
    have p1 : (s + 1) * (s * t + 1) = s * s * t + s * t + s + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, ← Nat.mul_assoc]; omega
    rw [p1, Nat.add_mul]
    simp only [Nat.mul_add, Nat.mul_one]
    have e1 : s * (s * s * t) = s * s * t * s := Nat.mul_comm s (s * s * t)
    have e2 : s * (s * t) = s * s * t := (Nat.mul_assoc s s t).symm
    have e3 : t * (s * s * t) = s * s * t * t := Nat.mul_comm t (s * s * t)
    have e4 : t * (s * t) = s * t * t := Nat.mul_comm t (s * t)
    have e5 : t * s = s * t := Nat.mul_comm t s
    rw [e1, e2, e3, e4, e5]; omega
  rw [hm, hq, hr]; omega
