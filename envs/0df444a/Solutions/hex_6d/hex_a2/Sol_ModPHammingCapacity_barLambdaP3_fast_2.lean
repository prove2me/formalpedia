-- Prove2me | solution 2 for ModPHammingCapacity.barLambdaP3_fast
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:58:20.431817+00:00
-- url     : https://prove2.me/submissions/92916479-8a42-462f-8b15-53b87c20cdaa

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_0e.hex_ef.Thm_ModPHammingCapacity_zwMul_scalar_left
import Theorems.hex_3f.hex_ed.Thm_ModPHammingCapacity_zwPow_one_minus_mod6
import Theorems.hex_c0.hex_cc.Thm_ModPHammingCapacity_zwPow_one_plus_mod6

open ModPHammingCapacity

theorem solution (n k : Nat) :
    barLambdaP3 n k =
    -((-27 : Int) ^ (k / 6) *
      zwTrace (zwMul (zwPow (1, 1) ((n - k) % 6)) (zwPow (1, -1) (k % 6)))) / 3 := by
  simp only [barLambdaP3]
  rw [zwPow_one_plus_mod6]
  have hkdiv : k = 6 * (k / 6) + k % 6 := (Nat.div_add_mod k 6).symm
  have hpow : zwPow (1, -1) k =
      ((-27 : Int) ^ (k / 6) * (zwPow (1, -1) (k % 6)).1,
       (-27 : Int) ^ (k / 6) * (zwPow (1, -1) (k % 6)).2) := by
    calc zwPow (1, -1) k = zwPow (1, -1) (6 * (k / 6) + k % 6) := by rw [← hkdiv]
      _ = _ := zwPow_one_minus_mod6 (k / 6) (k % 6)
  rw [hpow]
  have hmul_comm : ∀ u v : Int × Int, zwMul u v = zwMul v u := by
    intro ⟨a, b⟩ ⟨c, d⟩
    simp only [zwMul]
    apply Prod.ext
    · rw [Int.mul_comm a c, Int.mul_comm b d]
    · rw [Int.mul_comm a d, Int.mul_comm b c, Int.mul_comm b d, Int.add_comm (d * a) (c * b)]
  rw [hmul_comm, zwMul_scalar_left, hmul_comm (zwPow (1, -1) (k % 6))]
  simp only [zwTrace]
  have hlin : 2 * ((-27 : Int) ^ (k / 6) * (zwMul (zwPow (1, 1) ((n - k) % 6)) (zwPow (1, -1) (k % 6))).1) -
              (-27 : Int) ^ (k / 6) * (zwMul (zwPow (1, 1) ((n - k) % 6)) (zwPow (1, -1) (k % 6))).2 =
              (-27 : Int) ^ (k / 6) *
                (2 * (zwMul (zwPow (1, 1) ((n - k) % 6)) (zwPow (1, -1) (k % 6))).1 -
                 (zwMul (zwPow (1, 1) ((n - k) % 6)) (zwPow (1, -1) (k % 6))).2) := by
    rw [Int.mul_sub, Int.mul_left_comm]
  rw [hlin]
