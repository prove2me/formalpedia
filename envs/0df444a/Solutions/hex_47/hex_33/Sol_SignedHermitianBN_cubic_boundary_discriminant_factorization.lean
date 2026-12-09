-- Prove2me | solution 1 for SignedHermitianBN.cubic_boundary_discriminant_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:36:49.330049+00:00
-- url     : https://prove2.me/submissions/321948ba-5dc7-4001-abf1-9ba7b821db04

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5

theorem solution (t : Int) :
    -36 * t * (3 * t - 5) * (10 - 4 * t) + 32 * (t * t) * (10 - 4 * t) +
      4 * t * ((3 * t - 5) * (3 * t - 5)) - 4 * ((3 * t - 5) * (3 * t - 5) * (3 * t - 5)) -
      27 * t * ((10 - 4 * t) * (10 - 4 * t)) =
      -100 * (2 * t - 5) * (t * t - 3 * t + 1) := by
  have p1 : (3 * t - 5) * (3 * t - 5) = 9 * (t * t) - 30 * t + 25 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 3 * t * (3 * t) = 9 * (t * t) := by
      rw [Int.mul_assoc 3 t (3 * t), Int.mul_left_comm t 3 t, ← Int.mul_assoc 3 3 (t * t)]; rfl
    have a2 : 3 * t * 5 = 15 * t := by rw [Int.mul_comm (3 * t) 5, ← Int.mul_assoc 5 3 t]; rfl
    have a3 : 5 * (3 * t) = 15 * t := by rw [← Int.mul_assoc 5 3 t]; rfl
    rw [a1, a2, a3]; omega
  have p2 : (10 - 4 * t) * (10 - 4 * t) = 100 - 80 * t + 16 * (t * t) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 4 * t * (4 * t) = 16 * (t * t) := by
      rw [Int.mul_assoc 4 t (4 * t), Int.mul_left_comm t 4 t, ← Int.mul_assoc 4 4 (t * t)]; rfl
    have a2 : 10 * (4 * t) = 40 * t := by rw [← Int.mul_assoc 10 4 t]; rfl
    have a3 : 4 * t * 10 = 40 * t := by rw [Int.mul_comm (4 * t) 10, ← Int.mul_assoc 10 4 t]; rfl
    rw [a1, a2, a3]; omega
  have p3 : (3 * t - 5) * (10 - 4 * t) = -12 * (t * t) + 50 * t - 50 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 3 * t * (4 * t) = 12 * (t * t) := by
      rw [Int.mul_assoc 3 t (4 * t), Int.mul_left_comm t 4 t, ← Int.mul_assoc 3 4 (t * t)]; rfl
    have a2 : 3 * t * 10 = 30 * t := by rw [Int.mul_comm (3 * t) 10, ← Int.mul_assoc 10 3 t]; rfl
    have a3 : 5 * (4 * t) = 20 * t := by rw [← Int.mul_assoc 5 4 t]; rfl
    rw [a1, a2, a3]; omega
  have term1 : -36 * t * (3 * t - 5) * (10 - 4 * t) = 432 * (t * t * t) - 1800 * (t * t) + 1800 * t := by
    rw [Int.mul_assoc (-36 * t) (3 * t - 5) (10 - 4 * t), p3, Int.mul_sub, Int.mul_add]
    have a1 : -36 * t * (-12 * (t * t)) = 432 * (t * t * t) := by
      rw [Int.mul_assoc (-36) t (-12 * (t * t)), Int.mul_left_comm t (-12) (t * t),
          ← Int.mul_assoc (-36) (-12) (t * (t * t)), ← Int.mul_assoc t t t]; rfl
    have a2 : -36 * t * (50 * t) = -1800 * (t * t) := by
      rw [Int.mul_assoc (-36) t (50 * t), Int.mul_left_comm t 50 t, ← Int.mul_assoc (-36) 50 (t * t)]; rfl
    have a3 : -36 * t * 50 = -1800 * t := by
      rw [Int.mul_comm (-36 * t) 50, ← Int.mul_assoc 50 (-36) t]; rfl
    rw [a1, a2, a3]; omega
  have term2 : 32 * (t * t) * (10 - 4 * t) = 320 * (t * t) - 128 * (t * t * t) := by
    rw [Int.mul_sub]
    have a1 : 32 * (t * t) * 10 = 320 * (t * t) := by
      rw [Int.mul_comm (32 * (t * t)) 10, ← Int.mul_assoc 10 32 (t * t)]; rfl
    have a2 : 32 * (t * t) * (4 * t) = 128 * (t * t * t) := by
      rw [Int.mul_assoc 32 (t * t) (4 * t), Int.mul_left_comm (t * t) 4 t, ← Int.mul_assoc 32 4 (t * t * t)]; rfl
    rw [a1, a2]
  have term3 : 4 * t * ((3 * t - 5) * (3 * t - 5)) = 36 * (t * t * t) - 120 * (t * t) + 100 * t := by
    rw [p1, Int.mul_add, Int.mul_sub]
    have a1 : 4 * t * (9 * (t * t)) = 36 * (t * t * t) := by
      rw [Int.mul_assoc 4 t (9 * (t * t)), Int.mul_left_comm t 9 (t * t),
          ← Int.mul_assoc 4 9 (t * (t * t)), ← Int.mul_assoc t t t]; rfl
    have a2 : 4 * t * (30 * t) = 120 * (t * t) := by
      rw [Int.mul_assoc 4 t (30 * t), Int.mul_left_comm t 30 t, ← Int.mul_assoc 4 30 (t * t)]; rfl
    have a3 : 4 * t * 25 = 100 * t := by rw [Int.mul_comm (4 * t) 25, ← Int.mul_assoc 25 4 t]; rfl
    rw [a1, a2, a3]
  have term4 : 4 * ((3 * t - 5) * (3 * t - 5) * (3 * t - 5)) =
      108 * (t * t * t) - 540 * (t * t) + 900 * t - 500 := by
    rw [p1, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
    have a1 : 9 * (t * t) * (3 * t) = 27 * (t * t * t) := by
      rw [Int.mul_assoc 9 (t * t) (3 * t), Int.mul_left_comm (t * t) 3 t, ← Int.mul_assoc 9 3 (t * t * t)]; rfl
    have a2 : 30 * t * (3 * t) = 90 * (t * t) := by
      rw [Int.mul_assoc 30 t (3 * t), Int.mul_left_comm t 3 t, ← Int.mul_assoc 30 3 (t * t)]; rfl
    have a3 : 25 * (3 * t) = 75 * t := by rw [← Int.mul_assoc 25 3 t]; rfl
    have a4 : 9 * (t * t) * 5 = 45 * (t * t) := by rw [Int.mul_comm (9 * (t * t)) 5, ← Int.mul_assoc 5 9 (t * t)]; rfl
    have a5 : 30 * t * 5 = 150 * t := by rw [Int.mul_comm (30 * t) 5, ← Int.mul_assoc 5 30 t]; rfl
    rw [a1, a2, a3, a4, a5]; omega
  have term5 : 27 * t * ((10 - 4 * t) * (10 - 4 * t)) = 2700 * t - 2160 * (t * t) + 432 * (t * t * t) := by
    rw [p2, Int.mul_add, Int.mul_sub]
    have a1 : 27 * t * 100 = 2700 * t := by rw [Int.mul_comm (27 * t) 100, ← Int.mul_assoc 100 27 t]; rfl
    have a2 : 27 * t * (80 * t) = 2160 * (t * t) := by
      rw [Int.mul_assoc 27 t (80 * t), Int.mul_left_comm t 80 t, ← Int.mul_assoc 27 80 (t * t)]; rfl
    have a3 : 27 * t * (16 * (t * t)) = 432 * (t * t * t) := by
      rw [Int.mul_assoc 27 t (16 * (t * t)), Int.mul_left_comm t 16 (t * t),
          ← Int.mul_assoc 27 16 (t * (t * t)), ← Int.mul_assoc t t t]; rfl
    rw [a1, a2, a3]
  have hrhs : -100 * (2 * t - 5) * (t * t - 3 * t + 1) = -200 * (t * t * t) + 1100 * (t * t) - 1700 * t + 500 := by
    rw [Int.mul_assoc (-100) (2 * t - 5) (t * t - 3 * t + 1)]
    have hb : (2 * t - 5) * (t * t - 3 * t + 1) = 2 * (t * t * t) - 11 * (t * t) + 17 * t - 5 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_one]
      have a1 : 2 * t * (t * t) = 2 * (t * t * t) := by rw [Int.mul_assoc 2 t (t * t), ← Int.mul_assoc t t t]
      have a2 : 2 * t * (3 * t) = 6 * (t * t) := by
        rw [Int.mul_assoc 2 t (3 * t), Int.mul_left_comm t 3 t, ← Int.mul_assoc 2 3 (t * t)]; rfl
      have a3 : 5 * (3 * t) = 15 * t := by rw [← Int.mul_assoc 5 3 t]; rfl
      rw [a1, a2, a3]; omega
    rw [hb]; omega
  rw [term1, term2, term3, term4, term5, hrhs]
  omega
