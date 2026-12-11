-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm1_newton_e4_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:49:10.056198+00:00
-- url     : https://prove2.me/submissions/2e4f382b-e43b-435b-a2a8-36dd3a11f8db

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
import Theorems.hex_c9.hex_9b.Thm_SphericalTomaszewskiAll24_sq_nonneg_int
import Theorems.hex_76.hex_be.Thm_SphericalTomaszewskiAll24_thm1_elemSym2_nonneg
import Theorems.hex_c2.hex_3f.Thm_SphericalTomaszewskiAll24_thm1_newton_e3_bound

open SphericalTomaszewskiAll24

theorem solution : ∀ (xs : List Int), (∀ x ∈ xs, 0 ≤ x) →
    4 * elemSym4 xs ≤ xs.sum * elemSym3 xs
  | [], _ => Int.le_refl 0
  | x :: xs, h => by
    have hx : 0 ≤ x := h x (List.Mem.head xs)
    have hxs_all : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (List.Mem.tail x hy)
    have ih := solution xs hxs_all
    have he3_ub := thm1_newton_e3_bound xs hxs_all
    have he2_nn := thm1_elemSym2_nonneg xs hxs_all
    change 4 * (x * elemSym3 xs + elemSym4 xs) ≤ (x + xs.sum) * (x * elemSym2 xs + elemSym3 xs)
    have h1 : x * (3 * elemSym3 xs) ≤ x * (xs.sum * elemSym2 xs) := Int.mul_le_mul_of_nonneg_left he3_ub hx
    have h2 : 0 ≤ x * x * elemSym2 xs := Int.mul_nonneg (sq_nonneg_int x) he2_nn
    have hexp : (x + xs.sum) * (x * elemSym2 xs + elemSym3 xs) =
        x * x * elemSym2 xs + x * elemSym3 xs + x * (xs.sum * elemSym2 xs) + xs.sum * elemSym3 xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have ha1 : x * (x * elemSym2 xs) = x * x * elemSym2 xs := (Int.mul_assoc x x _).symm
      have ha2 : xs.sum * (x * elemSym2 xs) = x * (xs.sum * elemSym2 xs) := by
        rw [← Int.mul_assoc, Int.mul_comm xs.sum x, Int.mul_assoc]
      rw [ha1, ha2]
      omega
    rw [hexp]
    have h3 : x * (3 * elemSym3 xs) = 3 * (x * elemSym3 xs) := by
      rw [← Int.mul_assoc, Int.mul_comm x 3, Int.mul_assoc]
    omega
