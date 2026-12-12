-- Prove2me | solution 1 for SpectralSidonCore.sym2_sharp_rectangular_barrier_collision
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:08:10.245105+00:00
-- url     : https://prove2.me/submissions/08a3de7e-1e03-48a2-a3e0-7cae90fd1558

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution (k : Int) :
    (4 * k * k + 1 = (4 * k * k + 1) + 0)
    ∧ ((4 * k * k) * 1 - (2 * k) * (2 * k) = (4 * k * k + 1) * 0 - 0 * 0)
    ∧ ((4 * k * k - 1) * (4 * k * k - 1) + (4 * k) * (4 * k)
       = (4 * k * k + 1) * (4 * k * k + 1) + 0 * 0) := by
  have h4 : (2 : Int) * 2 = 4 := rfl
  have h2k : (2 * k) * (2 * k) = 4 * k * k := by
    calc (2 * k) * (2 * k) = (2 * 2) * (k * k) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 4 * k * k := by rw [h4, Int.mul_assoc]
  have h16 : (4 : Int) * 4 = 16 := rfl
  have h4k : (4 * k) * (4 * k) = 16 * (k * k) := by
    calc (4 * k) * (4 * k) = (4 * 4) * (k * k) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 16 * (k * k) := by rw [h16]
  refine ⟨by omega, ?_, ?_⟩
  · rw [Int.mul_one, h2k]
    omega
  · let A : Int := 4 * k * k
    have hL : (A - 1) * (A - 1) = A * A - 2 * A + 1 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
      omega
    have hR : (A + 1) * (A + 1) = A * A + 2 * A + 1 := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
      omega
    have h4A : 4 * A = 16 * (k * k) := by
      change 4 * (4 * k * k) = 16 * (k * k)
      calc 4 * (4 * k * k) = (4 * 4) * (k * k) := by
            simp only [Int.mul_assoc]
        _ = 16 * (k * k) := by rw [h16]
    change (A - 1) * (A - 1) + (4 * k) * (4 * k) = (A + 1) * (A + 1) + 0 * 0
    rw [hL, hR, h4k, Int.mul_zero, Int.add_zero]
    omega
