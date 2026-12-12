-- Prove2me | solution 1 for QuantumKineticProofreading.T15_N1_pareto_denominators_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:39:32.520709+00:00
-- url     : https://prove2.me/submissions/365661f2-f317-40d1-9497-e65a7149eb14

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_6c.hex_b3.Thm_QuantumKineticProofreading_int_mul_nonneg
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos

open QuantumKineticProofreading

theorem solution (p q r s Om g gphi : Int)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ r) (hs : 0 < s) (hOm : 0 < Om) (hg : 0 < g) (hgp : 0 ≤ gphi) :
    0 < (4 * (Om * Om) * p + q * (g * g) + q * g * gphi) ∧
    0 < (4 * (Om * Om) * (p * p) + p * q * g * gphi + (q * q) * (g * g)) ∧
    0 < (2 * (Om * Om) * (s + r) + r * g * gphi + r * (g * g)) := by
  have hOm2 : 0 < Om * Om := int_mul_pos hOm hOm
  have hg2 : 0 < g * g := int_mul_pos hg hg
  have hggp : 0 ≤ g * gphi := int_mul_nonneg (by omega) hgp
  have hd1 : 0 < 4 * (Om * Om) * p + q * (g * g) + q * g * gphi := by
    have a1 : 0 < 4 * (Om * Om) * p := int_mul_pos (int_mul_pos (by omega) hOm2) hp
    have a2 : 0 < q * (g * g) := int_mul_pos hq hg2
    have a3 : 0 ≤ q * g * gphi := by
      have t : q * g * gphi = q * (g * gphi) := Int.mul_assoc q g gphi
      rw [t]; exact int_mul_nonneg (by omega) hggp
    omega
  have hd2 : 0 < 4 * (Om * Om) * (p * p) + p * q * g * gphi + (q * q) * (g * g) := by
    have b1 : 0 < 4 * (Om * Om) * (p * p) := int_mul_pos (int_mul_pos (by omega) hOm2) (int_mul_pos hp hp)
    have b2 : 0 ≤ p * q * g * gphi := by
      have t : p * q * g * gphi = (p * q) * (g * gphi) := Int.mul_assoc (p * q) g gphi
      rw [t]; exact int_mul_nonneg (by have := int_mul_pos hp hq; omega) hggp
    have b3 : 0 < (q * q) * (g * g) := int_mul_pos (int_mul_pos hq hq) hg2
    omega
  have hd3 : 0 < 2 * (Om * Om) * (s + r) + r * g * gphi + r * (g * g) := by
    have c1 : 0 < 2 * (Om * Om) * (s + r) := int_mul_pos (int_mul_pos (by omega) hOm2) (by omega)
    have c2 : 0 ≤ r * g * gphi := by
      have t : r * g * gphi = r * (g * gphi) := Int.mul_assoc r g gphi
      rw [t]; exact int_mul_nonneg hr hggp
    have c3 : 0 ≤ r * (g * g) := int_mul_nonneg hr (by omega)
    omega
  exact ⟨hd1, hd2, hd3⟩
