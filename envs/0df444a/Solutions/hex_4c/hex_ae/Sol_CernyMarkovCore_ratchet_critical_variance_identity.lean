-- Prove2me | solution 1 for CernyMarkovCore.ratchet_critical_variance_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:40:04.857306+00:00
-- url     : https://prove2.me/submissions/0862dc3d-803e-4695-8d15-b294d716eba5

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (m : Int) :
    let G := fun r => r * (r + 1) * (2 * r * r + 2 * r - 1)
    let Vstep := fun r => 2 * r * (4 * r * r - 1)
    G m - G (m - 1) = Vstep m
    ∧ Vstep m - Vstep (m - 1) = 6 * (2 * m - 1) * (2 * m - 1) := by
  dsimp only
  have gm_exp : m * (m + 1) * (2 * m * m + 2 * m - 1)
      = 2 * (m * m * m * m) + 4 * (m * m * m) + (m * m) - m := by
    have a0 : m * (m + 1) = m * m + m := by rw [Int.mul_add, Int.mul_one]
    rw [a0]
    have a1 : (m * m) * (2 * m * m) = 2 * (m * m * m * m) := by
      calc (m * m) * (2 * m * m) = (m * m) * (2 * (m * m)) := by rw [Int.mul_assoc 2 m m]
        _ = 2 * ((m * m) * (m * m)) := by rw [Int.mul_comm (m * m) (2 * (m * m)), Int.mul_assoc, Int.mul_comm (m * m)]
        _ = 2 * (m * m * m * m) := by rw [← Int.mul_assoc (m * m) m m]
    have a2 : (m * m) * (2 * m) = 2 * (m * m * m) := by
      rw [Int.mul_comm (m * m) (2 * m), Int.mul_assoc 2, Int.mul_comm m (m * m)]
    have a3 : m * (2 * m * m) = 2 * (m * m * m) := by
      rw [Int.mul_assoc 2 m m, Int.mul_comm m (2 * (m * m)), Int.mul_assoc 2, Int.mul_comm (m * m) m, ← Int.mul_assoc m m m]
    have a4 : m * (2 * m) = 2 * (m * m) := by rw [← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc]
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_one, a1, a2, a3, a4]
    omega
  have gm1_exp : (m - 1) * (m - 1 + 1) * (2 * (m - 1) * (m - 1) + 2 * (m - 1) - 1)
      = 2 * (m * m * m * m) - 4 * (m * m * m) + (m * m) + m := by
    have h0 : m - 1 + 1 = m := by omega
    rw [h0]
    have a0 : (m - 1) * m = m * m - m := by rw [Int.sub_mul, Int.one_mul]
    have b0 : 2 * (m - 1) * (m - 1) + 2 * (m - 1) - 1 = 2 * (m * m) - 2 * m - 1 := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_one]
      have : 2 * m * m = 2 * (m * m) := Int.mul_assoc _ _ _
      omega
    rw [a0, b0]
    have a1 : (m * m) * (2 * (m * m)) = 2 * (m * m * m * m) := by
      rw [Int.mul_comm (m * m) (2 * (m * m)), Int.mul_assoc 2, ← Int.mul_assoc (m * m) m m]
    have a2 : (m * m) * (2 * m) = 2 * (m * m * m) := by
      rw [Int.mul_comm (m * m) (2 * m), Int.mul_assoc 2, Int.mul_comm m (m * m)]
    have a3 : m * (2 * (m * m)) = 2 * (m * m * m) := by
      rw [Int.mul_comm m (2 * (m * m)), Int.mul_assoc 2, Int.mul_comm (m * m) m, ← Int.mul_assoc m m m]
    have a4 : m * (2 * m) = 2 * (m * m) := by rw [← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc]
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_one, a1, a2, a3, a4]
    omega
  have vm_exp : 2 * m * (4 * m * m - 1) = 8 * (m * m * m) - 2 * m := by
    rw [Int.mul_sub, Int.mul_one]
    have : 2 * m * (4 * m * m) = 8 * (m * m * m) := by
      calc 2 * m * (4 * m * m) = 2 * m * (4 * (m * m)) := by rw [Int.mul_assoc 4 m m]
        _ = (2 * 4) * (m * (m * m)) := by
            rw [Int.mul_assoc 2 m, Int.mul_comm m (4 * (m * m)), Int.mul_assoc 4, ← Int.mul_assoc 2 4, Int.mul_comm (m * m) m]
        _ = 8 * (m * m * m) := by rw [← Int.mul_assoc m m m]; rfl
    rw [this]
  have vm1_exp : 2 * (m - 1) * (4 * (m - 1) * (m - 1) - 1)
      = 8 * (m * m * m) - 24 * (m * m) + 22 * m - 6 := by
    have b0 : 4 * (m - 1) * (m - 1) - 1 = 4 * (m * m) - 8 * m + 3 := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_one]
      have : 4 * m * m = 4 * (m * m) := Int.mul_assoc _ _ _
      omega
    rw [b0]
    have a1 : 2 * m * (4 * (m * m)) = 8 * (m * m * m) := by
      calc 2 * m * (4 * (m * m)) = (2 * 4) * (m * (m * m)) := by
            rw [Int.mul_assoc 2 m, Int.mul_comm m (4 * (m * m)), Int.mul_assoc 4, ← Int.mul_assoc 2 4, Int.mul_comm (m * m) m]
        _ = 8 * (m * m * m) := by rw [← Int.mul_assoc m m m]; rfl
    have a2 : 2 * m * (8 * m) = 16 * (m * m) := by
      calc 2 * m * (8 * m) = (2 * 8) * (m * m) := by
            rw [Int.mul_assoc 2 m, Int.mul_comm m (8 * m), Int.mul_assoc 8, ← Int.mul_assoc 2 8]
        _ = 16 * (m * m) := rfl
    have a3 : 2 * (4 * (m * m)) = 8 * (m * m) := by rw [← Int.mul_assoc]; rfl
    have a4 : 2 * (8 * m) = 16 * m := by rw [← Int.mul_assoc]; rfl
    have a5 : 2 * (m - 1) = 2 * m - 2 := by rw [Int.mul_sub, Int.mul_one]
    rw [a5]
    simp only [Int.sub_mul, Int.mul_add, Int.mul_sub, a1, a2, a3, a4]
    omega
  have rhs2_exp : 6 * (2 * m - 1) * (2 * m - 1) = 24 * (m * m) - 24 * m + 6 := by
    have a1 : (2 * m - 1) * (2 * m - 1) = 4 * (m * m) - 4 * m + 1 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
      have : 2 * m * (2 * m) = 4 * (m * m) := by
        calc 2 * m * (2 * m) = (2 * 2) * (m * m) := by
              rw [Int.mul_assoc 2 m, Int.mul_comm m (2 * m), Int.mul_assoc 2, ← Int.mul_assoc 2 2]
          _ = 4 * (m * m) := rfl
      omega
    rw [Int.mul_assoc 6, a1]
    have c1 : 6 * (4 * (m * m)) = 24 * (m * m) := by rw [← Int.mul_assoc]; rfl
    have c2 : 6 * (4 * m) = 24 * m := by rw [← Int.mul_assoc]; rfl
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one, c1, c2]
  constructor
  · rw [gm_exp, gm1_exp, vm_exp]; omega
  · rw [vm_exp, vm1_exp, rhs2_exp]; omega
