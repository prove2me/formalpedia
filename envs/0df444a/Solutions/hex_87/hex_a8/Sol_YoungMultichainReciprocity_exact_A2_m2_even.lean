-- Prove2me | solution 1 for YoungMultichainReciprocity.exact_A2_m2_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:48:57.234141+00:00
-- url     : https://prove2.me/submissions/89eecb81-4fda-484b-b786-dded1a1e728f

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
import Theorems.hex_05.hex_e4.Thm_YoungMultichainReciprocity_mul_4q2
import Theorems.hex_70.hex_f4.Thm_YoungMultichainReciprocity_twoC2m2_exact_sum

open YoungMultichainReciprocity

theorem solution (q : Nat) :
    4 * twoC2m2 (2 * q) q = q * ((2 * q) * (2 * q) + 8 * (2 * q) + 4) := by
  have h := twoC2m2_exact_sum (2 * q) q (Nat.le_refl (2 * q))
  have h1 : 4 * (twoC2m2 (2 * q) q + q * (q + 1) * (q + 2)) = 4 * ((2 * q + 1) * q * (q + 3)) :=
    congrArg (4 * ·) h
  -- Expand both sides in terms of q^3, q^2, q:
  have hexpL : 4 * (q * (q + 1) * (q + 2)) = 4 * (q * (q * q)) + 12 * (q * q) + 8 * q := by
    have hq12 : (q + 1) * (q + 2) = q * q + 3 * q + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [Nat.mul_assoc q (q + 1) (q + 2), hq12, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_add]
    have h3 : q * (3 * q) = 3 * (q * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 3, Nat.mul_assoc]
    rw [h3]; omega
  have hexpR : 4 * ((2 * q + 1) * q * (q + 3)) = 8 * (q * (q * q)) + 28 * (q * q) + 12 * q := by
    have hq2 : (2 * q + 1) * (q + 3) = 2 * (q * q) + 7 * q + 3 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : (2 * q) * q = 2 * (q * q) := Nat.mul_assoc 2 q q
      omega
    have hreord : (2 * q + 1) * q * (q + 3) = q * ((2 * q + 1) * (q + 3)) := by
      rw [Nat.mul_comm (2 * q + 1) q, Nat.mul_assoc]
    rw [hreord, hq2, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h2 : q * (2 * (q * q)) = 2 * (q * (q * q)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    have h7 : q * (7 * q) = 7 * (q * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 7, Nat.mul_assoc]
    rw [h2, h7]; omega
  have hexpGoal : q * ((2 * q) * (2 * q) + 8 * (2 * q) + 4)
      = 4 * (q * (q * q)) + 16 * (q * q) + 4 * q := by
    rw [mul_4q2, Nat.mul_add, Nat.mul_add]
    have h4 : q * (4 * (q * q)) = 4 * (q * (q * q)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 4, Nat.mul_assoc]
    have h16 : q * (8 * (2 * q)) = 16 * (q * q) := by
      have : 8 * (2 * q) = 16 * q := by omega
      rw [this, ← Nat.mul_assoc, Nat.mul_comm q 16, Nat.mul_assoc]
    rw [h4, h16]; omega
  rw [Nat.mul_add, hexpL, hexpR] at h1
  rw [hexpGoal]
  omega
