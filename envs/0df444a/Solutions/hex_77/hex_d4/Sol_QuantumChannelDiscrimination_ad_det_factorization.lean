-- Prove2me | solution 1 for QuantumChannelDiscrimination.ad_det_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:06:17.956835+00:00
-- url     : https://prove2.me/submissions/31668892-498b-4cc3-9682-e4fd3813a4f3

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (q D a1 a2 p P : Int) :
    ((2 * q - D) * (P - p)) * ((q * (a1 * a1) - (D - q) * (a2 * a2)) * p) -
      (q * a1 - (D - q) * a2) * (q * a1 - (D - q) * a2) * (p * (P - p)) =
    -(p * (P - p) * (q * (D - q) * ((a1 - a2) * (a1 - a2)))) := by
  have hfac : (2 * q - D) * (q * (a1 * a1) - (D - q) * (a2 * a2)) -
      (q * a1 - (D - q) * a2) * (q * a1 - (D - q) * a2) =
      -(q * (D - q) * ((a1 - a2) * (a1 - a2))) := by
    have hL1 : (2 * q - D) * (q * (a1 * a1) - (D - q) * (a2 * a2)) =
        (q - (D - q)) * (q * (a1 * a1) - (D - q) * (a2 * a2)) := by
      congr 1; omega
    rw [hL1]
    generalize hq' : D - q = q'
    have h1 : (q - q') * (q * (a1 * a1) - q' * (a2 * a2)) =
        q * q * (a1 * a1) - q * q' * (a2 * a2) - q' * q * (a1 * a1) + q' * q' * (a2 * a2) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have ha : q * (q * (a1 * a1)) = q * q * (a1 * a1) := by ac_rfl
      have hb : q * (q' * (a2 * a2)) = q * q' * (a2 * a2) := by ac_rfl
      have hc : q' * (q * (a1 * a1)) = q' * q * (a1 * a1) := by ac_rfl
      have hd : q' * (q' * (a2 * a2)) = q' * q' * (a2 * a2) := by ac_rfl
      rw [ha, hb, hc, hd]; omega
    have h2 : (q * a1 - q' * a2) * (q * a1 - q' * a2) =
        q * q * (a1 * a1) - 2 * (q * q' * (a1 * a2)) + q' * q' * (a2 * a2) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have ha : q * a1 * (q * a1) = q * q * (a1 * a1) := by ac_rfl
      have hb : q * a1 * (q' * a2) = q * q' * (a1 * a2) := by ac_rfl
      have hc : q' * a2 * (q * a1) = q * q' * (a1 * a2) := by ac_rfl
      have hd : q' * a2 * (q' * a2) = q' * q' * (a2 * a2) := by ac_rfl
      have he : q * q' * (a1 * a2) + q * q' * (a1 * a2) = 2 * (q * q' * (a1 * a2)) := by rw [Int.two_mul]
      rw [ha, hb, hc, hd]; omega
    have h3 : q * q' * ((a1 - a2) * (a1 - a2)) =
        q * q' * (a1 * a1) - 2 * (q * q' * (a1 * a2)) + q * q' * (a2 * a2) := by
      have hs : (a1 - a2) * (a1 - a2) = a1 * a1 - 2 * (a1 * a2) + a2 * a2 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a2 a1]
        have : a1 * a2 + a1 * a2 = 2 * (a1 * a2) := by rw [Int.two_mul]
        omega
      rw [hs, Int.mul_add, Int.mul_sub]
      have ha : q * q' * (2 * (a1 * a2)) = 2 * (q * q' * (a1 * a2)) := by ac_rfl
      rw [ha]
    have hcomm : q' * q * (a1 * a1) = q * q' * (a1 * a1) := by ac_rfl
    rw [h1, h2, h3, hcomm]; omega
  have hLHS : ((2 * q - D) * (P - p)) * ((q * (a1 * a1) - (D - q) * (a2 * a2)) * p) -
      (q * a1 - (D - q) * a2) * (q * a1 - (D - q) * a2) * (p * (P - p)) =
      (p * (P - p)) * ((2 * q - D) * (q * (a1 * a1) - (D - q) * (a2 * a2)) -
        (q * a1 - (D - q) * a2) * (q * a1 - (D - q) * a2)) := by
    have ha : ((2 * q - D) * (P - p)) * ((q * (a1 * a1) - (D - q) * (a2 * a2)) * p) =
        p * (P - p) * ((2 * q - D) * (q * (a1 * a1) - (D - q) * (a2 * a2))) := by ac_rfl
    have hb : (q * a1 - (D - q) * a2) * (q * a1 - (D - q) * a2) * (p * (P - p)) =
        p * (P - p) * ((q * a1 - (D - q) * a2) * (q * a1 - (D - q) * a2)) := by ac_rfl
    rw [ha, hb, ← Int.mul_sub]
  rw [hLHS, hfac, Int.mul_neg]
