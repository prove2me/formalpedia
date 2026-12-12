-- Prove2me | solution 1 for QuantumKineticProofreading.T30_chiral_triangle_nonreciprocity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:43:30.562429+00:00
-- url     : https://prove2.me/submissions/cbf69c84-81ff-433d-9de5-dd07e4d8b571

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos

open QuantumKineticProofreading

theorem solution (Om g t13 : Int)
    (hOm : 0 < Om) (hg : 0 < g) (ht : 0 < t13) :
    2 * (3 * (Om * Om * Om * Om) - 3 * (Om * Om) * g * t13 + 2 * (Om * Om) * (t13 * t13) +
         (g * g) * (t13 * t13) + t13 * t13 * t13 * t13) <
    2 * (3 * (Om * Om * Om * Om) + 3 * (Om * Om) * g * t13 + 2 * (Om * Om) * (t13 * t13) +
         (g * g) * (t13 * t13) + t13 * t13 * t13 * t13) := by
  have h1 : 0 < Om * Om := int_mul_pos hOm hOm
  have h2 : 0 < (Om * Om) * g := int_mul_pos h1 hg
  have h3 : 0 < (Om * Om) * g * t13 := int_mul_pos h2 ht
  have h4 : 3 * (Om * Om) * g * t13 = 3 * ((Om * Om) * g * t13) := by
    simp only [Int.mul_assoc]
  omega
