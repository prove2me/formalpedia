-- Prove2me | solution 1 for CrissCrossDeletion.T09_three_tier_sphere_packing_master
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:30:44.807247+00:00
-- url     : https://prove2.me/submissions/2ff28d29-24a5-4953-b5ae-f4a96aa59d1f

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution
    (mn s C1 C2a C2b Q B_bad L_low : Nat)
    (hs1 : 1 ≤ s) (hsmn : s ≤ mn)
    (hPack : mn * C1 + s * C2a + C2b ≤ Q)
    (hTierA : s * C2a ≤ B_bad)
    (hTierB : C2b ≤ L_low) :
    mn * s * (C1 + C2a + C2b) ≤ s * Q + (mn - s) * B_bad + (mn - 1) * s * L_low := by
  have h1mn : 1 ≤ mn := Nat.le_trans hs1 hsmn
  have hA : mn * C2a = s * C2a + (mn - s) * C2a := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hsmn]
  have hB : mn * C2b = C2b + (mn - 1) * C2b := by
    have hsplit : mn = 1 + (mn - 1) := (Nat.add_sub_of_le h1mn).symm
    conv => lhs; rw [hsplit]
    rw [Nat.add_mul, Nat.one_mul]
  have h1 : mn * (C1 + C2a + C2b) ≤ Q + (mn - s) * C2a + (mn - 1) * C2b := by
    rw [Nat.mul_add, Nat.mul_add, hA, hB]
    omega
  have hmul : mn * s * (C1 + C2a + C2b) ≤ s * Q + s * ((mn - s) * C2a) + s * ((mn - 1) * C2b) := by
    have hm := Nat.mul_le_mul_left s h1
    have hL : s * (mn * (C1 + C2a + C2b)) = mn * s * (C1 + C2a + C2b) := by
      rw [← Nat.mul_assoc s mn, Nat.mul_comm s mn]
    have hR : s * (Q + (mn - s) * C2a + (mn - 1) * C2b) =
        s * Q + s * ((mn - s) * C2a) + s * ((mn - 1) * C2b) := by
      rw [Nat.mul_add, Nat.mul_add]
    rw [hL, hR] at hm
    exact hm
  have hA2 : s * ((mn - s) * C2a) ≤ (mn - s) * B_bad := by
    rw [Nat.mul_left_comm s (mn - s) C2a]
    exact Nat.mul_le_mul_left (mn - s) hTierA
  have hB2 : s * ((mn - 1) * C2b) ≤ (mn - 1) * s * L_low := by
    rw [← Nat.mul_assoc, Nat.mul_comm s (mn - 1)]
    exact Nat.mul_le_mul_left ((mn - 1) * s) hTierB
  exact Nat.le_trans hmul (Nat.add_le_add (Nat.add_le_add_left hA2 (s * Q)) hB2)
