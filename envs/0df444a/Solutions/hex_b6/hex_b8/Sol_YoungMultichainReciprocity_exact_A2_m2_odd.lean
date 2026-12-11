-- Prove2me | solution 1 for YoungMultichainReciprocity.exact_A2_m2_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:49:14.942395+00:00
-- url     : https://prove2.me/submissions/ef7af150-4a5b-4605-9268-d4cec88e693e

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
import Theorems.hex_05.hex_e4.Thm_YoungMultichainReciprocity_mul_4q2
import Theorems.hex_70.hex_f4.Thm_YoungMultichainReciprocity_twoC2m2_exact_sum

open YoungMultichainReciprocity

theorem solution (q : Nat) :
    4 * twoC2m2 (2 * q + 1) q = q * ((2 * q + 1) * (2 * q + 1) + 8 * (2 * q + 1) + 7) := by
  have h := twoC2m2_exact_sum (2 * q + 1) q (by omega)
  have h1 : 4 * (twoC2m2 (2 * q + 1) q + q * (q + 1) * (q + 2)) = 4 * ((2 * q + 2) * q * (q + 3)) :=
    congrArg (4 * ·) h
  have hexpL : 4 * (q * (q + 1) * (q + 2)) = 4 * (q * (q * q)) + 12 * (q * q) + 8 * q := by
    have hq12 : (q + 1) * (q + 2) = q * q + 3 * q + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [Nat.mul_assoc q (q + 1) (q + 2), hq12, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_add]
    have h3 : q * (3 * q) = 3 * (q * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 3, Nat.mul_assoc]
    rw [h3]; omega
  have hexpR : 4 * ((2 * q + 2) * q * (q + 3)) = 8 * (q * (q * q)) + 32 * (q * q) + 24 * q := by
    have hq2 : (2 * q + 2) * (q + 3) = 2 * (q * q) + 8 * q + 6 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : (2 * q) * q = 2 * (q * q) := Nat.mul_assoc 2 q q
      omega
    have hreord : (2 * q + 2) * q * (q + 3) = q * ((2 * q + 2) * (q + 3)) := by
      rw [Nat.mul_comm (2 * q + 2) q, Nat.mul_assoc]
    rw [hreord, hq2, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h2 : q * (2 * (q * q)) = 2 * (q * (q * q)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    have h8 : q * (8 * q) = 8 * (q * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 8, Nat.mul_assoc]
    rw [h2, h8]; omega
  have hexpGoal : q * ((2 * q + 1) * (2 * q + 1) + 8 * (2 * q + 1) + 7)
      = 4 * (q * (q * q)) + 20 * (q * q) + 16 * q := by
    have hsq : (2 * q + 1) * (2 * q + 1) = 4 * (q * q) + 4 * q + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, mul_4q2]; omega
    rw [hsq]
    have hsum : 4 * (q * q) + 4 * q + 1 + 8 * (2 * q + 1) + 7 = 4 * (q * q) + 20 * q + 16 := by omega
    rw [hsum, Nat.mul_add, Nat.mul_add]
    have h4 : q * (4 * (q * q)) = 4 * (q * (q * q)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 4, Nat.mul_assoc]
    have h20 : q * (20 * q) = 20 * (q * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 20, Nat.mul_assoc]
    rw [h4, h20]; omega
  rw [Nat.mul_add, hexpL, hexpR] at h1
  rw [hexpGoal]
  omega
