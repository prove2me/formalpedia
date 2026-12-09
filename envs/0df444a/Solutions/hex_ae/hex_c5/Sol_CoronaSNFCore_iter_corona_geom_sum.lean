-- Prove2me | solution 1 for CoronaSNFCore.iter_corona_geom_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:04:32.746051+00:00
-- url     : https://prove2.me/submissions/b89adc7e-35f5-4ad6-973a-a95403254ec0

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem solution (k : Nat) : ∀ r : Nat,
    k * iterSatCount k r + 1 = (k + 1) ^ r
  | 0 => by simp [iterSatCount]
  | r + 1 => by
    have ih := solution k r
    change k * ((k + 1) * iterSatCount k r + 1) + 1 = (k + 1) ^ (r + 1)
    rw [Nat.pow_succ, ← ih]
    have hL : k * ((k + 1) * iterSatCount k r + 1) + 1
        = (k + 1) * (k * iterSatCount k r) + k + 1 := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm k (k + 1), Nat.mul_assoc]
    have hR : (k * iterSatCount k r + 1) * (k + 1)
        = (k + 1) * (k * iterSatCount k r) + k + 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k * iterSatCount k r) (k + 1)]
      omega
    rw [hL, hR]
