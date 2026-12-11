-- Prove2me | solution 1 for CommutatorEuler.weyl_koike_terada_j2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:15:26.681575+00:00
-- url     : https://prove2.me/submissions/66e2ef1c-59b8-4d10-8cb2-b99ed684e3e9

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (d : Int) :
    3 * (d * (d - 1)) * (d * (d - 1) + 2) - 2 * (d * (d - 1) * (d - 2) + 6 * d) * d =
    d * (d - 3) * (d + 1) * (d + 2) := by
  simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul]
  have t1 : d * d * d * d = d * (d * (d * d)) := by ac_rfl
  have t2 : d * (d * d) = d * d * d := by ac_rfl
  have h1 : 3 * (d * d - d) * (d * d - d) + 3 * (d * d - d) * 2
            - (2 * (d * d * d - 3 * (d * d) + 2 * d) * d + 12 * (d * d)) =
            d * d * d * d - 7 * (d * d) - 6 * d := by
    simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul]
    have a1 : d * d * d * d = d * (d * d) * d := by ac_rfl
    have a2 : d * (d * d) = d * d * d := by ac_rfl
    have a3 : d * d * (d * d) = d * d * d * d := by ac_rfl
    have a4 : 3 * (d * d) * (d * d) = 3 * (d * d * d * d) := by ac_rfl
    have a5 : 3 * (d * d) * d = 3 * (d * d * d) := by ac_rfl
    have a6 : 3 * d * (d * d) = 3 * (d * d * d) := by ac_rfl
    have a7 : 3 * d * d = 3 * (d * d) := by ac_rfl
    have a8 : 3 * (d * d) * 2 = 6 * (d * d) := by ac_rfl
    have a9 : 3 * d * 2 = 6 * d := by ac_rfl
    have a10 : 2 * (d * d * d) * d = 2 * (d * d * d * d) := by ac_rfl
    have a11 : 2 * (3 * (d * d)) * d = 6 * (d * d * d) := by ac_rfl
    have a12 : 2 * (2 * d) * d = 4 * (d * d) := by ac_rfl
    rw [a4, a5, a6, a7, a8, a9, a10, a11, a12]
    omega
  have h2 : d * (d - 3) * (d + 1) * (d + 2) = d * d * d * d - 7 * (d * d) - 6 * d := by
    simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul]
    have b1 : d * 3 * d * d = 3 * (d * d * d) := by ac_rfl
    have b2 : d * d * 1 * d = d * d * d := by ac_rfl
    have b3 : d * 3 * 1 * d = 3 * (d * d) := by ac_rfl
    have b4 : d * d * d * 2 = 2 * (d * d * d) := by ac_rfl
    have b5 : d * 3 * d * 2 = 6 * (d * d) := by ac_rfl
    have b6 : d * d * 1 * 2 = 2 * (d * d) := by ac_rfl
    have b7 : d * 3 * 1 * 2 = 6 * d := by ac_rfl
    rw [b1, b2, b3, b4, b5, b6, b7]
    omega
  have h3 : 2 * (d * (d - 1) * (d - 2) + 6 * d) * d =
            2 * (d * d * d - 3 * (d * d) + 2 * d) * d + 12 * (d * d) := by
    have p1 : d * (d - 1) * (d - 2) = d * d * d - 3 * (d * d) + 2 * d := by
      simp only [Int.mul_sub, Int.sub_mul]
      have c1 : d * 1 * d = d * d := by ac_rfl
      have c2 : d * d * 2 = 2 * (d * d) := by ac_rfl
      have c3 : d * 1 * 2 = 2 * d := by ac_rfl
      rw [c1, c2, c3]
      omega
    rw [p1, Int.mul_add, Int.add_mul]
    have c4 : 2 * (6 * d) * d = 12 * (d * d) := by ac_rfl
    rw [c4]
  have h4 : 3 * (d * (d - 1)) * (d * (d - 1) + 2) =
            3 * (d * d - d) * (d * d - d) + 3 * (d * d - d) * 2 := by
    have p2 : d * (d - 1) = d * d - d := by simp only [Int.mul_sub, Int.mul_one]
    rw [p2, Int.mul_add]
  have h5 : 3 * (d * (d - 1)) * (d * (d - 1) + 2) - 2 * (d * (d - 1) * (d - 2) + 6 * d) * d =
            d * (d - 3) * (d + 1) * (d + 2) := by
    rw [h4, h3, h1, ← h2]
  simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul] at h5
  exact h5
