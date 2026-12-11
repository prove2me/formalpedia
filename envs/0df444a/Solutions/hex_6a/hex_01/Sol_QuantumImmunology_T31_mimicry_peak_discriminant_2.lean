-- Prove2me | solution 2 for QuantumImmunology.T31_mimicry_peak_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:59:34.872333+00:00
-- url     : https://prove2.me/submissions/f26d45d2-e789-4025-bd29-4f9093adee84

import Theorems.hex_2f.hex_62.Thm_QuantumImmunology_sq_sub_eq

open QuantumImmunology

theorem solution (r S : Int) (hr : 0 < r) (hlt : r < S) :
    -- With 2*x* = S + r: 2*((S-r)^2 + 4*r*S - 2*r*(S+r)) = 2*(S^2 - r^2) > 0
    (S - r) * (S - r) + 4 * (r * S) - 2 * (r * (S + r)) = S * S - r * r ∧ 0 < S * S - r * r := by
  have hid : (S - r) * (S - r) + 4 * (r * S) - 2 * (r * (S + r)) = S * S - r * r := by
    rw [sq_sub_eq, Int.mul_add]
    have h1 : r * S = S * r := Int.mul_comm r S
    rw [h1]
    omega
  refine ⟨hid, ?_⟩
  have hfac : (S - r) * (S + r) = S * S - r * r := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm r S]; omega
  have hpos : 0 < (S - r) * (S + r) := Int.mul_pos (by omega) (by omega)
  omega
