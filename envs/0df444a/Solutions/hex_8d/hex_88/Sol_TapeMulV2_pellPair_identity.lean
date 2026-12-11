-- Prove2me | solution 1 for TapeMulV2.pellPair_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:06:16.612158+00:00
-- url     : https://prove2.me/submissions/7e1883bd-0dbe-47bf-97a9-882fe61f1f98

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_9e.hex_0c.Thm_TapeMulV2_int_pow_two_eq

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (j : Nat) :
    ((pellPair j).1 : Int) ^ 2 - 2 * ((pellPair j).2 : Int) ^ 2 = (-1 : Int) ^ (j + 1) := by
  induction j with
  | zero => decide
  | succ j ih =>
      simp only [pellPair]
      generalize pellPair j = pq at *
      rcases pq with ⟨P, Q⟩
      simp only at *
      have halg : ((P + 2 * Q : Nat) : Int) ^ 2 - 2 * ((P + Q : Nat) : Int) ^ 2 =
          -(((P : Int) ^ 2) - 2 * ((Q : Int) ^ 2)) := by
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add, int_pow_two_eq, int_pow_two_eq,
            int_pow_two_eq, int_pow_two_eq]
        have h1 : ((P : Int) + (2 : Int) * (Q : Int)) * ((P : Int) + (2 : Int) * (Q : Int)) =
            (P : Int) * (P : Int) + 4 * ((P : Int) * (Q : Int)) + 4 * ((Q : Int) * (Q : Int)) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          have c1 : (P : Int) * (2 * (Q : Int)) = 2 * ((P : Int) * (Q : Int)) := by
            rw [← Int.mul_assoc, Int.mul_comm (P : Int) 2, Int.mul_assoc]
          have c2 : 2 * (Q : Int) * (P : Int) = 2 * ((P : Int) * (Q : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (Q : Int) (P : Int)]
          have c3 : 2 * (Q : Int) * (2 * (Q : Int)) = 4 * ((Q : Int) * (Q : Int)) := by
            calc 2 * (Q : Int) * (2 * (Q : Int))
                = 2 * ((Q : Int) * (2 * (Q : Int))) := Int.mul_assoc _ _ _
              _ = 2 * (2 * ((Q : Int) * (Q : Int))) := by
                    rw [← Int.mul_assoc (Q : Int), Int.mul_comm (Q : Int) 2, Int.mul_assoc]
              _ = (2 * 2) * ((Q : Int) * (Q : Int)) := (Int.mul_assoc _ _ _).symm
              _ = 4 * ((Q : Int) * (Q : Int)) := rfl
          omega
        have h2 : ((P : Int) + (Q : Int)) * ((P : Int) + (Q : Int)) =
            (P : Int) * (P : Int) + 2 * ((P : Int) * (Q : Int)) + (Q : Int) * (Q : Int) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (Q : Int) (P : Int)]
          omega
        change ((P : Int) + (2 : Int) * (Q : Int)) * ((P : Int) + (2 : Int) * (Q : Int)) -
            2 * (((P : Int) + (Q : Int)) * ((P : Int) + (Q : Int))) =
            -((P : Int) * (P : Int) - 2 * ((Q : Int) * (Q : Int)))
        rw [h1, h2]; omega
      rw [halg, ih, Int.pow_succ]
      omega
