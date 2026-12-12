-- Prove2me | solution 4 for HadamardRenyiCore.hermite_quartic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:50:00.131377+00:00
-- url     : https://prove2.me/submissions/95579dcb-c22c-4e89-8e74-7aee49c6fc33

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0
import Theorems.hex_6a.hex_61.Thm_HadamardRenyiCore_expand_sq_add
import Theorems.hex_1a.hex_75.Thm_HadamardRenyiCore_expand_sq_sub
import Theorems.hex_40.hex_a9.Thm_HadamardRenyiCore_mul_swap_mid
import Theorems.hex_0f.hex_fb.Thm_HadamardRenyiCore_sq_mul_sq

open HadamardRenyiCore

theorem solution (M b u : Int) :
    hermiteQuad M b u - (u * u) * (u * u) =
      ((u - b) * (u - b)) * ((M - u) * (M + u + 2 * b)) := by
  unfold hermiteQuad
  have hsq : (u - b) * (u - b) = u * u - 2 * (u * b) + b * b := expand_sq_sub u b
  have hM : (M - u) * (M + u + 2 * b) = M * M + 2 * (b * M) - u * u - 2 * (u * b) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have c1 : M * u = u * M := Int.mul_comm M u
    have c2 : M * (2 * b) = 2 * (b * M) := by
      rw [Int.mul_comm M (2 * b), Int.mul_assoc 2 b M]
    have c3 : u * (2 * b) = 2 * (u * b) := by
      rw [Int.mul_comm u (2 * b), Int.mul_assoc 2 b u, Int.mul_comm b u]
    omega
  rw [hsq, hM]
  have hYY : (2 * (u * b)) * (2 * (u * b)) = 4 * ((b * b) * (u * u)) := by
    calc (2 * (u * b)) * (2 * (u * b))
        = (2 * 2) * ((u * b) * (u * b)) := mul_swap_mid 2 (u * b) 2 (u * b)
      _ = 4 * ((b * u) * (b * u)) := by rw [Int.mul_comm u b]; rfl
      _ = 4 * ((b * b) * (u * u)) := by rw [← sq_mul_sq b u]
  have hWY : ((M * M + 2 * (b * M)) + b * b) * (2 * (u * b)) =
      2 * b * ((M + b) * (M + b)) * u := by
    have hmb : (M + b) * (M + b) = (M * M + 2 * (b * M)) + b * b := by
      rw [expand_sq_add M b, Int.mul_comm M b]
    rw [← hmb]
    calc ((M + b) * (M + b)) * (2 * (u * b))
        = ((M + b) * (M + b)) * ((2 * b) * u) := by
            rw [Int.mul_comm u b, ← Int.mul_assoc 2 b u]
      _ = (((M + b) * (M + b)) * (2 * b)) * u := (Int.mul_assoc _ _ _).symm
      _ = ((2 * b) * ((M + b) * (M + b))) * u := by rw [Int.mul_comm _ (2 * b)]
  have hWZ : (M * M + 2 * (b * M)) * (b * b) = (b * b) * (M * (M + 2 * b)) := by
    have hm2 : M * (M + 2 * b) = M * M + 2 * (b * M) := by
      rw [Int.mul_add, Int.mul_comm M (2 * b), Int.mul_assoc 2 b M]
    rw [hm2, Int.mul_comm _ (b * b)]
  have hgen : ∀ (X Y Z W : Int), Y * Y = 4 * (Z * X) →
      (X - Y + Z) * (W - X - Y) = (W + 3 * Z) * X - (W + Z) * Y + W * Z - X * X := by
    intro X Y Z W hY
    rw [Int.add_mul, Int.sub_mul]
    repeat rw [Int.mul_sub]
    rw [hY]
    have c1 : X * W = W * X := Int.mul_comm X W
    have c2 : Y * W = W * Y := Int.mul_comm Y W
    have c3 : Y * X = X * Y := Int.mul_comm Y X
    have c4 : Z * W = W * Z := Int.mul_comm Z W
    have c5 : Z * Y = Y * Z := Int.mul_comm Z Y
    have c6 : (W + 3 * Z) * X = W * X + 3 * (Z * X) := by
      rw [Int.add_mul, Int.mul_assoc 3 Z X]
    have c7 : (W + Z) * Y = W * Y + Z * Y := Int.add_mul W Z Y
    rw [c1, c2, c3, c4, c5, c6, c7]
    omega
  have hRHS := hgen (u * u) (2 * (u * b)) (b * b) (M * M + 2 * (b * M)) hYY
  rw [hRHS, hWY, hWZ]
