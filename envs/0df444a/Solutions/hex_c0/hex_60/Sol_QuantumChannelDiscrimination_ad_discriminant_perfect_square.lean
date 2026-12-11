-- Prove2me | solution 1 for QuantumChannelDiscrimination.ad_discriminant_perfect_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:06:29.33668+00:00
-- url     : https://prove2.me/submissions/b1011bb6-ca33-4916-8cfd-4f8008664afc

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (q D u1 u2 : Int) :
    (q * u1 - (D - q) * u2) * (q * u1 - (D - q) * u2) -
      (2 * q - D) * (q * (u1 * u1) - (D - q) * (u2 * u2)) =
    q * (D - q) * ((u1 - u2) * (u1 - u2)) := by
  have h1 : (2 * q - D) * (q * (u1 * u1) - (D - q) * (u2 * u2)) =
      (q - (D - q)) * (q * (u1 * u1) - (D - q) * (u2 * u2)) := by
    congr 1; omega
  rw [h1]
  generalize hq' : D - q = q'
  have hA : (q * u1 - q' * u2) * (q * u1 - q' * u2) =
      q * q * (u1 * u1) - 2 * (q * q' * (u1 * u2)) + q' * q' * (u2 * u2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : q * u1 * (q * u1) = q * q * (u1 * u1) := by ac_rfl
    have hb : q * u1 * (q' * u2) = q * q' * (u1 * u2) := by ac_rfl
    have hc : q' * u2 * (q * u1) = q * q' * (u1 * u2) := by ac_rfl
    have hd : q' * u2 * (q' * u2) = q' * q' * (u2 * u2) := by ac_rfl
    have he : q * q' * (u1 * u2) + q * q' * (u1 * u2) = 2 * (q * q' * (u1 * u2)) := by rw [Int.two_mul]
    rw [ha, hb, hc, hd]; omega
  have hB : (q - q') * (q * (u1 * u1) - q' * (u2 * u2)) =
      q * q * (u1 * u1) - q * q' * (u2 * u2) - q * q' * (u1 * u1) + q' * q' * (u2 * u2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : q * (q * (u1 * u1)) = q * q * (u1 * u1) := by ac_rfl
    have hb : q * (q' * (u2 * u2)) = q * q' * (u2 * u2) := by ac_rfl
    have hc : q' * (q * (u1 * u1)) = q * q' * (u1 * u1) := by ac_rfl
    have hd : q' * (q' * (u2 * u2)) = q' * q' * (u2 * u2) := by ac_rfl
    rw [ha, hb, hc, hd]; omega
  have hC : q * q' * ((u1 - u2) * (u1 - u2)) =
      q * q' * (u1 * u1) - 2 * (q * q' * (u1 * u2)) + q * q' * (u2 * u2) := by
    have hs : (u1 - u2) * (u1 - u2) = u1 * u1 - 2 * (u1 * u2) + u2 * u2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm u2 u1]
      have : u1 * u2 + u1 * u2 = 2 * (u1 * u2) := by rw [Int.two_mul]
      omega
    rw [hs, Int.mul_add, Int.mul_sub]
    have ha : q * q' * (2 * (u1 * u2)) = 2 * (q * q' * (u1 * u2)) := by ac_rfl
    rw [ha]
  rw [hA, hB, hC]; omega
