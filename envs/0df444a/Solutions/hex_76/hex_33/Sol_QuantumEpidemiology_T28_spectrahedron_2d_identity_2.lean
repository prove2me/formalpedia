-- Prove2me | solution 2 for QuantumEpidemiology.T28_spectrahedron_2d_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:27:40.977473+00:00
-- url     : https://prove2.me/submissions/1012f386-f998-48b8-a0cd-b98b9911e5ea

import Theorems.hex_1c.hex_38.Thm_QuantumEpidemiology_two_mul_eq

open QuantumEpidemiology

theorem solution (a c D : Int) :
    a * a + c * c + 2 * (D - a) * (D - c) = D * D + (a + c - D) * (a + c - D) := by
  have e1 : (D - a) * (D - c) = D * D - D * c - a * D + a * c := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e2 : (a + c - D) * (a + c - D) =
      a * a + c * c + D * D + 2 * (a * c) - 2 * (a * D) - 2 * (D * c) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
    have cm1 : c * a = a * c := Int.mul_comm c a
    have cm2 : D * a = a * D := Int.mul_comm D a
    have cm3 : c * D = D * c := Int.mul_comm c D
    rw [cm1, cm2, cm3, two_mul_eq (a * c), two_mul_eq (a * D), two_mul_eq (D * c)]
    omega
  rw [Int.mul_assoc, e1, e2, two_mul_eq (D * D - D * c - a * D + a * c),
      two_mul_eq (a * c), two_mul_eq (a * D), two_mul_eq (D * c)]
  omega
