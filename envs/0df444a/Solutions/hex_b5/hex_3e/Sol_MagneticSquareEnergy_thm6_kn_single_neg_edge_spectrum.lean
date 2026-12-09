-- Prove2me | solution 1 for MagneticSquareEnergy.thm6_kn_single_neg_edge_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:36:04.834133+00:00
-- url     : https://prove2.me/submissions/04a762dd-0798-445c-862a-c5af99e732ac

import Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27

open MagneticSquareEnergy MagneticSquareEnergy.ZQuat

theorem solution (n : Int) :
    ((n - 4) * (n - 4) + 4 * (3 * n - 7) = (n + 6) * (n - 2)) ∧
    (((n + 2) * (n + 2) - 8) * ((n + 2) * (n + 2) - 8) -
      (n + 2) * (n + 2) * ((n + 6) * (n - 2)) = 64) := by
  constructor
  · simp only [Int.sub_mul, Int.mul_sub, Int.add_mul]
    have h1 : n * 4 = 4 * n := Int.mul_comm n 4
    have h2 : n * 2 = 2 * n := Int.mul_comm n 2
    have h3 : n * 6 = 6 * n := Int.mul_comm n 6
    omega
  · -- Write u = (n + 2)^2; then (n + 6)*(n - 2) = u - 16, so (u - 8)^2 - u*(u - 16) = 64!
    have hrel : (n + 6) * (n - 2) = (n + 2) * (n + 2) - 16 := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
      have h1 : n * 2 = 2 * n := Int.mul_comm n 2
      have h2 : n * 6 = 6 * n := Int.mul_comm n 6
      omega
    rw [hrel]
    generalize (n + 2) * (n + 2) = u
    simp only [Int.sub_mul, Int.mul_sub]
    have h1 : u * 8 = 8 * u := Int.mul_comm u 8
    have h2 : u * 16 = 16 * u := Int.mul_comm u 16
    omega
