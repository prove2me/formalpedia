-- Prove2me | solution 1 for QuantumChannelDiscrimination.ad_watrous_dual_quadratic_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:06:40.779894+00:00
-- url     : https://prove2.me/submissions/49b446d7-89a0-4f08-b56f-7c853ac61155

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE
import Theorems.hex_c0.hex_60.Thm_QuantumChannelDiscrimination_ad_discriminant_perfect_square

open QuantumChannelDiscrimination

theorem solution (q D a1 a2 : Int)
    (hq0 : 0 < q) (hqD : q < D) (hne : a1 ≠ a2) :
    0 < (q * a1 - (D - q) * a2) * (q * a1 - (D - q) * a2) -
        (2 * q - D) * (q * (a1 * a1) - (D - q) * (a2 * a2)) := by
  rw [ad_discriminant_perfect_square q D a1 a2]
  have h1 : 0 < q * (D - q) := Int.mul_pos hq0 (by omega)
  have h2 : 0 < (a1 - a2) * (a1 - a2) := by
    rcases Int.lt_or_gt_of_ne (by omega : a1 - a2 ≠ 0) with hlt | hgt
    · have hp : 0 < -(a1 - a2) := by omega
      have hsq : (-(a1 - a2)) * (-(a1 - a2)) = (a1 - a2) * (a1 - a2) := Int.neg_mul_neg _ _
      rw [← hsq]; exact Int.mul_pos hp hp
    · exact Int.mul_pos hgt hgt
  exact Int.mul_pos h1 h2
