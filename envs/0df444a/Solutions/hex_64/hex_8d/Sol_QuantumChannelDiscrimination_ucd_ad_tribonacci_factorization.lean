-- Prove2me | solution 1 for QuantumChannelDiscrimination.ucd_ad_tribonacci_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:12:11.475401+00:00
-- url     : https://prove2.me/submissions/9dfd55af-0417-4882-a36e-02477fda3f18

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (a D : Int) (ha0 : 0 ≤ a) (haD : a ≤ D) :
    (D * D) * (D * D) - (a * a) * (a * a + 2 * (a * D) + 2 * (D * D)) =
      (D + a) * (D * (D * D) - a * (D * D) - (a * a) * D - a * (a * a)) ∧
    a * a ≤ a * D := by
  refine ⟨?_, Int.mul_le_mul_of_nonneg_left haD ha0⟩
  have hL : (a * a) * (a * a + 2 * (a * D) + 2 * (D * D)) =
      a * a * (a * a) + 2 * (a * (a * a) * D) + 2 * (a * a * (D * D)) := by
    rw [Int.mul_add, Int.mul_add]
    have h1 : a * a * (2 * (a * D)) = 2 * (a * (a * a) * D) := by ac_rfl
    have h2 : a * a * (2 * (D * D)) = 2 * (a * a * (D * D)) := by ac_rfl
    rw [h1, h2]
  have hR : (D + a) * (D * (D * D) - a * (D * D) - (a * a) * D - a * (a * a)) =
      D * D * (D * D) - a * a * (a * a) - 2 * (a * (a * a) * D) - 2 * (a * a * (D * D)) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have h1 : D * (D * (D * D)) = D * D * (D * D) := by ac_rfl
    have h2 : D * (a * (D * D)) = a * (D * (D * D)) := by ac_rfl
    have h3 : D * ((a * a) * D) = a * a * (D * D) := by ac_rfl
    have h4 : D * (a * (a * a)) = a * (a * a) * D := by ac_rfl
    have h5 : a * (D * (D * D)) = a * (D * (D * D)) := rfl
    have h6 : a * (a * (D * D)) = a * a * (D * D) := by ac_rfl
    have h7 : a * ((a * a) * D) = a * (a * a) * D := by ac_rfl
    have h8 : a * (a * (a * a)) = a * a * (a * a) := by ac_rfl
    rw [h1, h2, h3, h4, h6, h7, h8]; omega
  rw [hL, hR]; omega
