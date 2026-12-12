-- Prove2me | solution 2 for QuantumKineticProofreading.T32_chiral_triangle_rectification_exact_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:18:33.735135+00:00
-- url     : https://prove2.me/submissions/5ff6dc96-0fcf-49db-87e4-0f8ca2212c00

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos
import Theorems.hex_18.hex_d5.Thm_QuantumKineticProofreading_int_sq_nonneg
import Theorems.hex_7c.hex_d3.Thm_QuantumKineticProofreading_mul_lin2
import Theorems.hex_c8.hex_d7.Thm_QuantumKineticProofreading_mul_quad_quad2

open QuantumKineticProofreading

theorem solution (y q : Int) (hq : 0 < q) :
    0 < 4 * (y * y - 3 * y * q + 3 * (q * q)) ∧
    (7 * (y * y - 3 * y * q + 3 * (q * q)) - (y * y + 3 * y * q + 3 * (q * q))) *
    (7 * (y * y - 3 * y * q + 3 * (q * q)) - (y * y + 3 * y * q + 3 * (q * q))) ≤
    48 * ((y * y - 3 * y * q + 3 * (q * q)) * (y * y - 3 * y * q + 3 * (q * q))) := by
  have hden : 4 * (y * y - 3 * y * q + 3 * (q * q)) =
      (2 * y - 3 * q) * (2 * y - 3 * q) + 3 * (q * q) := by
    have hsq : (2 * y - 3 * q) * (2 * y - 3 * q) = 4 * (y * y) + (-12) * (y * q) + 9 * (q * q) := by
      have e : 2 * y - 3 * q = 2 * y + (-3) * q := by omega
      rw [e, mul_lin2]; rfl
    rw [hsq]
    have e2 : 3 * y * q = 3 * (y * q) := Int.mul_assoc 3 y q
    rw [e2]
    omega
  have hq2 : 0 < q * q := int_mul_pos hq hq
  have hsq1 : 0 ≤ (2 * y - 3 * q) * (2 * y - 3 * q) := int_sq_nonneg (2 * y - 3 * q)
  have hdenpos : 0 < 4 * (y * y - 3 * y * q + 3 * (q * q)) := by omega
  have hceil :
      48 * ((y * y - 3 * y * q + 3 * (q * q)) * (y * y - 3 * y * q + 3 * (q * q))) -
      (7 * (y * y - 3 * y * q + 3 * (q * q)) - (y * y + 3 * y * q + 3 * (q * q))) *
      (7 * (y * y - 3 * y * q + 3 * (q * q)) - (y * y + 3 * y * q + 3 * (q * q))) =
      12 * ((y * y - 3 * (q * q)) * (y * y - 3 * (q * q))) := by
    have ha : y * y - 3 * y * q + 3 * (q * q) = 1 * (y * y) + (-3) * (y * q) + 3 * (q * q) := by
      simp only [Int.one_mul, Int.mul_assoc]; omega
    have hb : 7 * (y * y - 3 * y * q + 3 * (q * q)) - (y * y + 3 * y * q + 3 * (q * q)) =
        6 * (y * y) + (-24) * (y * q) + 18 * (q * q) := by
      simp only [Int.mul_assoc]; omega
    have hc : y * y - 3 * (q * q) = 1 * (y * y) + 0 * (y * q) + (-3) * (q * q) := by
      simp only [Int.one_mul, Int.zero_mul]; omega
    have ma : (1 * (y * y) + (-3) * (y * q) + 3 * (q * q)) * (1 * (y * y) + (-3) * (y * q) + 3 * (q * q)) =
        1 * (y * y * y * y) + (-6) * (y * y * y * q) + 15 * (y * y * q * q) + (-18) * (y * q * q * q) + 9 * (q * q * q * q) := by
      rw [mul_quad_quad2]; rfl
    have mb : (6 * (y * y) + (-24) * (y * q) + 18 * (q * q)) * (6 * (y * y) + (-24) * (y * q) + 18 * (q * q)) =
        36 * (y * y * y * y) + (-288) * (y * y * y * q) + 792 * (y * y * q * q) + (-864) * (y * q * q * q) + 324 * (q * q * q * q) := by
      rw [mul_quad_quad2]; rfl
    have mc : (1 * (y * y) + 0 * (y * q) + (-3) * (q * q)) * (1 * (y * y) + 0 * (y * q) + (-3) * (q * q)) =
        1 * (y * y * y * y) + 0 * (y * y * y * q) + (-6) * (y * y * q * q) + 0 * (y * q * q * q) + 9 * (q * q * q * q) := by
      rw [mul_quad_quad2]; rfl
    rw [hb, ha, hc, ma, mb, mc]
    omega
  have hsq2 : 0 ≤ (y * y - 3 * (q * q)) * (y * y - 3 * (q * q)) :=
    int_sq_nonneg (y * y - 3 * (q * q))
  exact ⟨hdenpos, by omega⟩
