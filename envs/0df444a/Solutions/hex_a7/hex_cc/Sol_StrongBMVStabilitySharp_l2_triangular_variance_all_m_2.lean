-- Prove2me | solution 2 for StrongBMVStabilitySharp.l2_triangular_variance_all_m
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:50:54.950697+00:00
-- url     : https://prove2.me/submissions/722debaf-02a4-4e3c-8ffa-0aea4b4889b5

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
import Theorems.hex_60.hex_29.Thm_StrongBMVStabilitySharp_triM_eq_binom
import Theorems.hex_ab.hex_87.Thm_StrongBMVStabilitySharp_triS1_closed
import Theorems.hex_ac.hex_13.Thm_StrongBMVStabilitySharp_triS2_closed

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m : Nat) (hm : m ≥ 1) :
    72 * (triM m * triS2 m - triS1 m * triS1 m)
      = ((m : Int) * (m : Int)) * (((m : Int) - 1) * ((m : Int) - 1)) * ((m : Int) - 2) * ((m : Int) + 1) := by
  have h0 := triM_eq_binom m
  have h1 := triS1_closed m hm
  have h2 := triS2_closed m hm
  have eA : 72 * (triM m * triS2 m) = 3 * ((2 * triM m) * (12 * triS2 m)) := by
    calc 72 * (triM m * triS2 m) = 3 * (24 * (triM m * triS2 m)) := by omega
    _ = 3 * ((2 * 12) * (triM m * triS2 m)) := rfl
    _ = 3 * ((2 * triM m) * (12 * triS2 m)) := by
          congr 1
          calc (2 * 12) * (triM m * triS2 m) = 2 * (12 * (triM m * triS2 m)) := Int.mul_assoc _ _ _
          _ = 2 * (triM m * (12 * triS2 m)) := by rw [Int.mul_left_comm 12 (triM m)]
          _ = (2 * triM m) * (12 * triS2 m) := (Int.mul_assoc 2 (triM m) _).symm
  have eB : 72 * (triS1 m * triS1 m) = 2 * ((6 * triS1 m) * (6 * triS1 m)) := by
    calc 72 * (triS1 m * triS1 m) = 2 * (36 * (triS1 m * triS1 m)) := by omega
    _ = 2 * ((6 * 6) * (triS1 m * triS1 m)) := rfl
    _ = 2 * ((6 * triS1 m) * (6 * triS1 m)) := by
          congr 1
          calc (6 * 6) * (triS1 m * triS1 m) = 6 * (6 * (triS1 m * triS1 m)) := Int.mul_assoc _ _ _
          _ = 6 * (triS1 m * (6 * triS1 m)) := by rw [Int.mul_left_comm 6 (triS1 m)]
          _ = (6 * triS1 m) * (6 * triS1 m) := (Int.mul_assoc 6 (triS1 m) _).symm
  rw [Int.mul_sub, eA, eB, h0, h1, h2]
  generalize (m : Int) = x
  have facA : 3 * ((x * (x - 1)) * (x * (x - 1) * (x - 1) * (x - 2)))
            = ((x * x) * ((x - 1) * (x - 1)) * (x - 2)) * (3 * (x - 1)) := by
    have p : (x * (x - 1)) * (x * (x - 1) * (x - 1) * (x - 2))
           = ((x * x) * ((x - 1) * (x - 1)) * (x - 2)) * (x - 1) := by
      calc (x * (x - 1)) * (x * (x - 1) * (x - 1) * (x - 2))
          = (x * (x - 1)) * ((x * (x - 1)) * ((x - 1) * (x - 2))) := by simp only [Int.mul_assoc]
      _ = ((x * (x - 1)) * (x * (x - 1))) * ((x - 1) * (x - 2)) := (Int.mul_assoc _ _ _).symm
      _ = ((x * x) * ((x - 1) * (x - 1))) * ((x - 2) * (x - 1)) := by
            congr 1
            · calc (x * (x - 1)) * (x * (x - 1))
                  = x * ((x - 1) * (x * (x - 1))) := Int.mul_assoc _ _ _
              _ = x * (x * ((x - 1) * (x - 1))) := by rw [Int.mul_left_comm (x - 1) x]
              _ = (x * x) * ((x - 1) * (x - 1)) := (Int.mul_assoc _ _ _).symm
            · exact Int.mul_comm (x - 1) (x - 2)
      _ = ((x * x) * ((x - 1) * (x - 1)) * (x - 2)) * (x - 1) := (Int.mul_assoc _ _ _).symm
    rw [p, Int.mul_left_comm 3]
  have facB : 2 * ((x * (x - 1) * (x - 2)) * (x * (x - 1) * (x - 2)))
            = ((x * x) * ((x - 1) * (x - 1)) * (x - 2)) * (2 * (x - 2)) := by
    have p : (x * (x - 1) * (x - 2)) * (x * (x - 1) * (x - 2))
           = ((x * x) * ((x - 1) * (x - 1)) * (x - 2)) * (x - 2) := by
      calc (x * (x - 1) * (x - 2)) * (x * (x - 1) * (x - 2))
          = (x * (x - 1)) * ((x - 2) * ((x * (x - 1)) * (x - 2))) := by simp only [Int.mul_assoc]
      _ = (x * (x - 1)) * ((x * (x - 1)) * ((x - 2) * (x - 2))) := by rw [Int.mul_left_comm (x - 2) (x * (x - 1))]
      _ = ((x * (x - 1)) * (x * (x - 1))) * ((x - 2) * (x - 2)) := (Int.mul_assoc _ _ _).symm
      _ = ((x * x) * ((x - 1) * (x - 1))) * ((x - 2) * (x - 2)) := by
            congr 1
            calc (x * (x - 1)) * (x * (x - 1))
                = x * ((x - 1) * (x * (x - 1))) := Int.mul_assoc _ _ _
            _ = x * (x * ((x - 1) * (x - 1))) := by rw [Int.mul_left_comm (x - 1) x]
            _ = (x * x) * ((x - 1) * (x - 1)) := (Int.mul_assoc _ _ _).symm
      _ = ((x * x) * ((x - 1) * (x - 1)) * (x - 2)) * (x - 2) := (Int.mul_assoc _ _ _).symm
    rw [p, Int.mul_left_comm 2]
  rw [facA, facB, ← Int.mul_sub]
  congr 1; omega
