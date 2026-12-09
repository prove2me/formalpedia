-- Prove2me | solution 1 for GaussianSymplecticCore.matDet_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:34:07.257924+00:00
-- url     : https://prove2.me/submissions/aefe6ee0-7a7f-4baf-b66d-e7635ff9b090

import Definitions.hex_af.hex_17.Def_GaussianSymplecticCore_8G2ARP

open GaussianSymplecticCore

theorem solution (X Y : Mat2) : matDet (matMul X Y) = matDet X * matDet Y := by
  unfold matDet matMul
  have h1 : (X.a * Y.a + X.b * Y.c) * (X.c * Y.b + X.d * Y.d) =
      X.a * Y.a * (X.c * Y.b) + X.a * Y.a * (X.d * Y.d) +
      X.b * Y.c * (X.c * Y.b) + X.b * Y.c * (X.d * Y.d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : (X.a * Y.b + X.b * Y.d) * (X.c * Y.a + X.d * Y.c) =
      X.a * Y.b * (X.c * Y.a) + X.a * Y.b * (X.d * Y.c) +
      X.b * Y.d * (X.c * Y.a) + X.b * Y.d * (X.d * Y.c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h3 : (X.a * X.d - X.b * X.c) * (Y.a * Y.d - Y.b * Y.c) =
      X.a * X.d * (Y.a * Y.d) - X.a * X.d * (Y.b * Y.c) -
      X.b * X.c * (Y.a * Y.d) + X.b * X.c * (Y.b * Y.c) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have c1 : X.a * Y.a * (X.c * Y.b) = X.a * Y.b * (X.c * Y.a) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm Y.a X.c Y.b, Int.mul_comm Y.a Y.b, Int.mul_left_comm X.c Y.b Y.a]
  have c2 : X.b * Y.c * (X.d * Y.d) = X.b * Y.d * (X.d * Y.c) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm Y.c X.d Y.d, Int.mul_comm Y.c Y.d, Int.mul_left_comm X.d Y.d Y.c]
  have c3 : X.a * Y.a * (X.d * Y.d) = X.a * X.d * (Y.a * Y.d) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have c4 : X.b * Y.c * (X.c * Y.b) = X.b * X.c * (Y.b * Y.c) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm Y.c X.c Y.b, Int.mul_comm Y.c Y.b]
  have c5 : X.a * Y.b * (X.d * Y.c) = X.a * X.d * (Y.b * Y.c) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have c6 : X.b * Y.d * (X.c * Y.a) = X.b * X.c * (Y.a * Y.d) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm Y.d X.c Y.a, Int.mul_comm Y.d Y.a]
  rw [h1, h2, h3, c1, c2, c3, c4, c5, c6]
  omega
