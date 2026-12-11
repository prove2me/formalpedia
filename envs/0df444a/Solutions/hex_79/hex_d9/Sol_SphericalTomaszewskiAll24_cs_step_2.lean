-- Prove2me | solution 2 for SphericalTomaszewskiAll24.cs_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:37:53.114465+00:00
-- url     : https://prove2.me/submissions/2ede0c1d-e329-4d4b-aa5e-2d828f8c1b23

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
import Theorems.hex_c9.hex_9b.Thm_SphericalTomaszewskiAll24_sq_nonneg_int

open SphericalTomaszewskiAll24

theorem solution (x y A B D : Int) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : D * D ≤ A * B) :
    (x * y + D) * (x * y + D) ≤ (x * x + A) * (y * y + B) := by
  if hA0 : A = 0 then
    subst hA0
    have hD0 : D * D ≤ 0 := by simpa using hD
    have hDnn : 0 ≤ D * D := sq_nonneg_int D
    have hDeq : D * D = 0 := Int.le_antisymm hD0 hDnn
    have hDz : D = 0 := by
      rcases Int.mul_eq_zero.mp hDeq with h | h <;> exact h
    subst hDz
    have h1 : 0 ≤ x * x * B := Int.mul_nonneg (sq_nonneg_int x) hB
    have hexp : (x * x + 0) * (y * y + B) = x * y * (x * y) + x * x * B := by
      rw [Int.add_zero, Int.mul_add]
      have : x * y * (x * y) = x * x * (y * y) := by
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm y x y]
      omega
    rw [Int.add_zero, hexp]
    omega
  else
    have hApos : 0 < A := by omega
    have hsq1 : 0 ≤ (y * A - x * D) * (y * A - x * D) := sq_nonneg_int _
    have hsq2 : 0 ≤ (x * x + A) * (A * B - D * D) :=
      Int.mul_nonneg (Int.add_nonneg (sq_nonneg_int x) hA) (by omega)
    have hid : A * ((x * x + A) * (y * y + B) - (x * y + D) * (x * y + D)) =
        (y * A - x * D) * (y * A - x * D) + (x * x + A) * (A * B - D * D) := by
      have e1 : (x * x + A) * (y * y + B) = x * x * (y * y) + x * x * B + A * (y * y) + A * B := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      have e2 : (x * y + D) * (x * y + D) = x * x * (y * y) + 2 * (x * y * D) + D * D := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have hxy : x * y * (x * y) = x * x * (y * y) := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm y x y]
        have hcomm : D * (x * y) = x * y * D := Int.mul_comm D (x * y)
        rw [hxy, hcomm]; omega
      have e3 : (y * A - x * D) * (y * A - x * D) =
          y * y * (A * A) - 2 * (A * (x * y * D)) + x * x * (D * D) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have t1 : y * A * (y * A) = y * y * (A * A) := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm A y A]
        have t2 : y * A * (x * D) = A * (x * y * D) := by
          have s1 : y * A * (x * D) = A * y * (x * D) := by rw [Int.mul_comm y A]
          have s2 : A * y * (x * D) = A * (y * (x * D)) := Int.mul_assoc A y (x * D)
          have s3 : y * (x * D) = x * y * D := by
            rw [← Int.mul_assoc, Int.mul_comm y x]
          rw [s1, s2, s3]
        have t3 : x * D * (y * A) = A * (x * y * D) := by
          rw [Int.mul_comm (x * D) (y * A)]; exact t2
        have t4 : x * D * (x * D) = x * x * (D * D) := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm D x D]
        rw [t1, t2, t3, t4]; omega
      have e4 : (x * x + A) * (A * B - D * D) =
          x * x * (A * B) - x * x * (D * D) + A * (A * B) - A * (D * D) := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
      rw [e1, e2, e3, e4]
      have hd1 : x * x * (y * y) + x * x * B + A * (y * y) + A * B -
          (x * x * (y * y) + 2 * (x * y * D) + D * D) =
          x * x * B + A * (y * y) + A * B - 2 * (x * y * D) - D * D := by omega
      rw [hd1, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
      have h2a : A * (2 * (x * y * D)) = 2 * (A * (x * y * D)) := by
        rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
      have c1 : A * (x * x * B) = x * x * (A * B) := by
        rw [← Int.mul_assoc, Int.mul_comm A (x * x), Int.mul_assoc]
      have c2 : A * (A * (y * y)) = y * y * (A * A) := by
        rw [← Int.mul_assoc, Int.mul_comm (A * A) (y * y)]
      rw [h2a, c1, c2]
      omega
    have hprod_nn : 0 ≤ A * ((x * x + A) * (y * y + B) - (x * y + D) * (x * y + D)) := by
      rw [hid]; exact Int.add_nonneg hsq1 hsq2
    rcases Int.le_total 0 ((x * x + A) * (y * y + B) - (x * y + D) * (x * y + D)) with hge | hle
    · omega
    · if heq : (x * x + A) * (y * y + B) - (x * y + D) * (x * y + D) = 0 then
        omega
      else
        have hneg : (x * x + A) * (y * y + B) - (x * y + D) * (x * y + D) < 0 := by omega
        have hpn : A * ((x * x + A) * (y * y + B) - (x * y + D) * (x * y + D)) < 0 :=
          Int.mul_neg_of_pos_of_neg hApos hneg
        omega
