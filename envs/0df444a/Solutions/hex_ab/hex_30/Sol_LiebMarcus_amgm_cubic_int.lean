-- Prove2me | solution 1 for LiebMarcus.amgm_cubic_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:44:08.785654+00:00
-- url     : https://prove2.me/submissions/3d0c7bfe-6f55-4ce0-a281-a6206d9d86b8

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX
import Theorems.hex_fc.hex_00.Thm_LiebMarcus_int_sq_nonneg

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * x * y * z ≤ (x + y + z) * (x + y + z) * (x + y + z) := by
  have h1 : 0 ≤ x * ((y - z) * (y - z)) := Int.mul_nonneg hx (int_sq_nonneg _)
  have h2 : 0 ≤ y * ((z - x) * (z - x)) := Int.mul_nonneg hy (int_sq_nonneg _)
  have h3 : 0 ≤ z * ((x - y) * (x - y)) := Int.mul_nonneg hz (int_sq_nonneg _)
  have h4 : 0 ≤ (x + y + z) * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) :=
    Int.mul_nonneg (by omega)
      (Int.add_nonneg (Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)) (int_sq_nonneg _))
  -- Exact identity:
  -- 2 * ((x+y+z)^3 - 27*x*y*z)
  --   = (x+y+z)*((x-y)^2 + (y-z)^2 + (z-x)^2) + 6*(x*(y-z)^2 + y*(z-x)^2 + z*(x-y)^2)
  have sq : ∀ a b : Int, (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    intro a b; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
  -- Compute (x+y+z)^3 directly by distributing
  have hcube : (x + y + z) * (x + y + z) * (x + y + z) =
      x * x * x + y * y * y + z * z * z +
      3 * (x * x * y) + 3 * (x * y * y) + 3 * (y * y * z) +
      3 * (y * z * z) + 3 * (z * z * x) + 3 * (z * x * x) + 6 * (x * y * z) := by
    have hsq : (x + y + z) * (x + y + z) =
        x * x + y * y + z * z + 2 * (x * y) + 2 * (y * z) + 2 * (z * x) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_comm y x, Int.mul_comm z y, Int.mul_comm x z]
      omega
    rw [hsq]
    simp only [Int.add_mul, Int.mul_add]
    have e1 : x * x * z = z * x * x := by rw [Int.mul_comm (x * x) z, ← Int.mul_assoc]
    have e2 : y * y * x = x * y * y := by rw [Int.mul_comm (y * y) x, ← Int.mul_assoc]
    have e3 : z * z * y = y * z * z := by rw [Int.mul_comm (z * z) y, ← Int.mul_assoc]
    have e4 : 2 * (x * y) * x = 2 * (x * x * y) := by
      rw [Int.mul_assoc 2, Int.mul_right_comm x y x]
    have e5 : 2 * (x * y) * y = 2 * (x * y * y) := by
      rw [Int.mul_assoc 2]
    have e6 : 2 * (x * y) * z = 2 * (x * y * z) := by
      rw [Int.mul_assoc 2]
    have e7 : 2 * (y * z) * x = 2 * (x * y * z) := by
      rw [Int.mul_assoc 2, Int.mul_comm (y * z) x, ← Int.mul_assoc x y z]
    have e8 : 2 * (y * z) * y = 2 * (y * y * z) := by
      rw [Int.mul_assoc 2, Int.mul_right_comm y z y]
    have e9 : 2 * (y * z) * z = 2 * (y * z * z) := by
      rw [Int.mul_assoc 2]
    have e10 : 2 * (z * x) * x = 2 * (z * x * x) := by
      rw [Int.mul_assoc 2]
    have e11 : 2 * (z * x) * y = 2 * (x * y * z) := by
      rw [Int.mul_assoc 2, Int.mul_comm z x, Int.mul_right_comm x z y]
    have e12 : 2 * (z * x) * z = 2 * (z * z * x) := by
      rw [Int.mul_assoc 2, Int.mul_right_comm z x z]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
    omega
  have hrhs1 : (x + y + z) * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) =
      2 * (x * x * x + y * y * y + z * z * z) - 6 * (x * y * z) := by
    rw [sq x y, sq y z, sq z x]
    have hsimp : x * x - 2 * (x * y) + y * y + (y * y - 2 * (y * z) + z * z) +
        (z * z - 2 * (z * x) + x * x) =
        2 * (x * x) + 2 * (y * y) + 2 * (z * z) - 2 * (x * y) - 2 * (y * z) - 2 * (z * x) := by
      omega
    rw [hsimp]
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
    have f1 : ∀ u v : Int, u * (2 * v) = 2 * (u * v) := fun u v => Int.mul_left_comm u 2 v
    simp only [f1]
    have p1 : x * (x * x) = x * x * x := (Int.mul_assoc x x x).symm
    have p2 : y * (y * y) = y * y * y := (Int.mul_assoc y y y).symm
    have p3 : z * (z * z) = z * z * z := (Int.mul_assoc z z z).symm
    have p4 : x * (y * y) = x * y * y := (Int.mul_assoc x y y).symm
    have p5 : x * (z * z) = z * z * x := Int.mul_comm x (z * z)
    have p6 : y * (x * x) = x * x * y := Int.mul_comm y (x * x)
    have p7 : y * (z * z) = y * z * z := (Int.mul_assoc y z z).symm
    have p8 : z * (x * x) = z * x * x := (Int.mul_assoc z x x).symm
    have p9 : z * (y * y) = y * y * z := Int.mul_comm z (y * y)
    have p10 : x * (x * y) = x * x * y := (Int.mul_assoc x x y).symm
    have p11 : x * (y * z) = x * y * z := (Int.mul_assoc x y z).symm
    have p12 : x * (z * x) = z * x * x := by rw [Int.mul_comm x (z * x)]
    have p13 : y * (x * y) = x * y * y := by rw [Int.mul_left_comm y x y, ← Int.mul_assoc]
    have p14 : y * (y * z) = y * y * z := (Int.mul_assoc y y z).symm
    have p15 : y * (z * x) = x * y * z := by
      rw [Int.mul_comm z x, Int.mul_left_comm y x z, ← Int.mul_assoc]
    have p16 : z * (x * y) = x * y * z := Int.mul_comm z (x * y)
    have p17 : z * (y * z) = y * z * z := by rw [Int.mul_left_comm z y z, ← Int.mul_assoc]
    have p18 : z * (z * x) = z * z * x := (Int.mul_assoc z z x).symm
    rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18]
    omega
  have hrhs2 : x * ((y - z) * (y - z)) + y * ((z - x) * (z - x)) + z * ((x - y) * (x - y)) =
      x * y * y + z * z * x + y * z * z + x * x * y + z * x * x + y * y * z - 6 * (x * y * z) := by
    rw [sq y z, sq z x, sq x y]
    simp only [Int.mul_add, Int.mul_sub]
    have f1 : ∀ u v : Int, u * (2 * v) = 2 * (u * v) := fun u v => Int.mul_left_comm u 2 v
    simp only [f1]
    have p4 : x * (y * y) = x * y * y := (Int.mul_assoc x y y).symm
    have p5 : x * (z * z) = z * z * x := Int.mul_comm x (z * z)
    have p6 : y * (x * x) = x * x * y := Int.mul_comm y (x * x)
    have p7 : y * (z * z) = y * z * z := (Int.mul_assoc y z z).symm
    have p8 : z * (x * x) = z * x * x := (Int.mul_assoc z x x).symm
    have p9 : z * (y * y) = y * y * z := Int.mul_comm z (y * y)
    have p11 : x * (y * z) = x * y * z := (Int.mul_assoc x y z).symm
    have p15 : y * (z * x) = x * y * z := by
      rw [Int.mul_comm z x, Int.mul_left_comm y x z, ← Int.mul_assoc]
    have p16 : z * (x * y) = x * y * z := Int.mul_comm z (x * y)
    rw [p4, p5, p6, p7, p8, p9, p11, p15, p16]
    omega
  have h27 : 27 * x * y * z = 27 * (x * y * z) := by
    rw [Int.mul_assoc 27 x y, Int.mul_assoc 27 (x * y) z]
  rw [h27, hcube]
  omega
