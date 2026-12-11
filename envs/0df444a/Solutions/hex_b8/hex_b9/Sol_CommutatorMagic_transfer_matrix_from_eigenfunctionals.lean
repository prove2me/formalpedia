-- Prove2me | solution 1 for CommutatorMagic.transfer_matrix_from_eigenfunctionals
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:42:56.007771+00:00
-- url     : https://prove2.me/submissions/28c234aa-8086-4cd8-9b22-258dc678637d

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution (s a b j1 j2 j1' j2' : Int)
    (hL : j1' - 2 * j2' = (a - 2 * b) * (j1 - 2 * j2))
    (hS : 7 * (j1' + 2 * j2') - 3 * s = (a + 2 * b) * (7 * (j1 + 2 * j2) - 3 * s)) :
    28 * j1' = 28 * (a * j1 + 4 * b * j2) + 6 * s - 6 * ((a + 2 * b) * s) ∧
    28 * j2' = 28 * (b * j1 + a * j2) + 3 * s - 3 * ((a + 2 * b) * s) := by
  have h1 : (a - 2 * b) * (j1 - 2 * j2) = a * j1 - 2 * (a * j2) - 2 * (b * j1) + 4 * (b * j2) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have t1 : a * (2 * j2) = 2 * (a * j2) := by ac_rfl
    have t2 : (2 * b) * j1 = 2 * (b * j1) := by ac_rfl
    have t3 : (2 * b) * (2 * j2) = 4 * (b * j2) := by ac_rfl
    rw [t1, t2, t3]; omega
  have h2 : (a + 2 * b) * (7 * (j1 + 2 * j2) - 3 * s)
      = 7 * (a * j1) + 14 * (a * j2) + 14 * (b * j1) + 28 * (b * j2) - 3 * ((a + 2 * b) * s) := by
    rw [Int.mul_sub]
    have u1 : (a + 2 * b) * (7 * (j1 + 2 * j2))
        = 7 * (a * j1) + 14 * (a * j2) + 14 * (b * j1) + 28 * (b * j2) := by
      simp only [Int.add_mul, Int.mul_add]
      have v1 : a * (7 * j1) = 7 * (a * j1) := by ac_rfl
      have v2 : a * (7 * (2 * j2)) = 14 * (a * j2) := by ac_rfl
      have v3 : (2 * b) * (7 * j1) = 14 * (b * j1) := by ac_rfl
      have v4 : (2 * b) * (7 * (2 * j2)) = 28 * (b * j2) := by ac_rfl
      rw [v1, v2, v3, v4]; omega
    have u2 : (a + 2 * b) * (3 * s) = 3 * ((a + 2 * b) * s) := by ac_rfl
    rw [u1, u2]
  rw [h1] at hL
  rw [h2] at hS
  have p1 : 28 * (a * j1 + 4 * b * j2) = 28 * (a * j1) + 112 * (b * j2) := by
    rw [Int.mul_add]
    have w1 : 28 * (4 * b * j2) = 112 * (b * j2) := by ac_rfl
    rw [w1]
  have p2 : 28 * (b * j1 + a * j2) = 28 * (b * j1) + 28 * (a * j2) := by
    rw [Int.mul_add]
  rw [p1, p2]
  exact ⟨by omega, by omega⟩
