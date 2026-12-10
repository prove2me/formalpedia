-- Prove2me | solution 1 for AirrF41BiluLinialAllDegree.am_hm_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:15:42.899843+00:00
-- url     : https://prove2.me/submissions/a9b9d01c-276a-43cd-b510-81f5cce78bc8

import Definitions.hex_dc.hex_a0.Def_BiluLinialAllDegreeCore_9E28MD

open AirrF41BiluLinialAllDegree

theorem solution (a b : Nat) :
    4 * (a * b) ≤ (a + b) * (a + b) := by
  have hexp : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
    omega
  rw [hexp]
  by_cases h : a ≤ b
  · have hb : b = a + (b - a) := by omega
    have hsq : a * a + b * b ≥ 2 * (a * b) := by
      rw [hb]
      have e1 : (a + (b - a)) * (a + (b - a)) = a * a + 2 * (a * (b - a)) + (b - a) * (b - a) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (b - a) a]; omega
      have e2 : 2 * (a * (a + (b - a))) = 2 * (a * a) + 2 * (a * (b - a)) := by
        rw [Nat.mul_add, Nat.mul_add]
      rw [e1, e2]; omega
    omega
  · have ha : a = b + (a - b) := by omega
    have hsq : a * a + b * b ≥ 2 * (a * b) := by
      rw [ha]
      have e1 : (b + (a - b)) * (b + (a - b)) = b * b + 2 * (b * (a - b)) + (a - b) * (a - b) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (a - b) b]; omega
      have e2 : 2 * ((b + (a - b)) * b) = 2 * (b * b) + 2 * (b * (a - b)) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm (a - b) b]
      rw [e1, e2]; omega
    omega
