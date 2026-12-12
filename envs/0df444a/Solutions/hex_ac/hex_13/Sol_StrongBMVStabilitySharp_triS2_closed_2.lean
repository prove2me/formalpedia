-- Prove2me | solution 2 for StrongBMVStabilitySharp.triS2_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:50:38.100762+00:00
-- url     : https://prove2.me/submissions/663419bb-12f3-4e7e-ae4a-0519b51c87d5

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
import Theorems.hex_88.hex_19.Thm_StrongBMVStabilitySharp_sumInt_add
import Theorems.hex_1b.hex_91.Thm_StrongBMVStabilitySharp_sumInt_congr
import Theorems.hex_be.hex_c9.Thm_StrongBMVStabilitySharp_sum_sq

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m : Nat) (hm : m ≥ 1) :
    12 * triS2 m = (m : Int) * ((m : Int) - 1) * ((m : Int) - 1) * ((m : Int) - 2) := by
  cases m with
  | zero => omega
  | succ k =>
    induction k with
    | zero => rfl
    | succ r ih =>
      have ihr := ih (by omega)
      unfold triS2 at ihr ⊢
      have h1 : r + 1 + 1 - 1 = r + 1 := by omega
      have h2 : r + 1 - 1 = r := by omega
      rw [h1]; rw [h2] at ihr
      have hstep : sumInt (r + 1) (fun i => ((r + 1 - i : Nat) : Int) * ((i : Int) * (i : Int)))
                 = sumInt r (fun i => ((r - i : Nat) : Int) * ((i : Int) * (i : Int)))
                   + sumInt (r + 1) (fun i => (i : Int) * (i : Int)) := by
        change sumInt r (fun i => ((r + 1 - i : Nat) : Int) * ((i : Int) * (i : Int))) + ((r + 1 - r : Nat) : Int) * ((r : Int) * (r : Int))
             = sumInt r (fun i => ((r - i : Nat) : Int) * ((i : Int) * (i : Int))) + (sumInt r (fun i => (i : Int) * (i : Int)) + (r : Int) * (r : Int))
        have hlast : ((r + 1 - r : Nat) : Int) * ((r : Int) * (r : Int)) = (r : Int) * (r : Int) := by
          have e : ((r + 1 - r : Nat) : Int) = 1 := by omega
          rw [e, Int.one_mul]
        have hsum : sumInt r (fun i => ((r + 1 - i : Nat) : Int) * ((i : Int) * (i : Int)))
                  = sumInt r (fun i => ((r - i : Nat) : Int) * ((i : Int) * (i : Int)) + (i : Int) * (i : Int)) := by
          apply sumInt_congr; intro i hi
          have he : ((r + 1 - i : Nat) : Int) = ((r - i : Nat) : Int) + 1 := by omega
          rw [he, Int.add_mul, Int.one_mul]
        rw [hsum, sumInt_add, hlast]; omega
      rw [hstep]
      have hsq := sum_sq (r + 1)
      have hcast1 : ((r + 1 + 1 : Nat) : Int) = (r : Int) + 2 := by omega
      have hcast2 : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      rw [hcast1]; rw [hcast2] at ihr hsq
      have hexp : ((r : Int) + 2) * ((r : Int) + 2 - 1) * ((r : Int) + 2 - 1) * ((r : Int) + 2 - 2)
                = ((r : Int) + 1) * ((r : Int) + 1 - 1) * ((r : Int) + 1 - 1) * ((r : Int) + 1 - 2)
                  + 2 * (((r : Int) + 1) * ((r : Int) + 1 - 1) * (2 * ((r : Int) + 1) - 1)) := by
        have e1 : (r : Int) + 2 - 1 = (r : Int) + 1 := by omega
        have e2 : (r : Int) + 2 - 2 = (r : Int) := by omega
        have e3 : (r : Int) + 1 - 1 = (r : Int) := by omega
        have e4 : (r : Int) + 1 - 2 = (r : Int) - 1 := by omega
        have e5 : 2 * ((r : Int) + 1) - 1 = 2 * (r : Int) + 1 := by omega
        rw [e1, e2, e3, e4, e5]
        have t1 : ((r : Int) + 2) * ((r : Int) + 1) * ((r : Int) + 1) * (r : Int)
                = (((r : Int) + 1) * (r : Int)) * (((r : Int) + 2) * ((r : Int) + 1)) := by
          calc ((r : Int) + 2) * ((r : Int) + 1) * ((r : Int) + 1) * (r : Int)
              = (((r : Int) + 2) * ((r : Int) + 1)) * (((r : Int) + 1) * (r : Int)) := by simp only [Int.mul_assoc]
          _ = (((r : Int) + 1) * (r : Int)) * (((r : Int) + 2) * ((r : Int) + 1)) := Int.mul_comm _ _
        have t2 : ((r : Int) + 1) * (r : Int) * (r : Int) * ((r : Int) - 1)
                = (((r : Int) + 1) * (r : Int)) * ((r : Int) * ((r : Int) - 1)) := by simp only [Int.mul_assoc]
        have t3 : 2 * (((r : Int) + 1) * (r : Int) * (2 * (r : Int) + 1))
                = (((r : Int) + 1) * (r : Int)) * (2 * (2 * (r : Int) + 1)) :=
          Int.mul_left_comm 2 (((r : Int) + 1) * (r : Int)) (2 * (r : Int) + 1)
        rw [t1, t2, t3, ← Int.mul_add]
        congr 1
        have q1 : ((r : Int) + 2) * ((r : Int) + 1) = (r : Int) * (r : Int) + 3 * (r : Int) + 2 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
        have q2 : (r : Int) * ((r : Int) - 1) = (r : Int) * (r : Int) - (r : Int) := by
          rw [Int.mul_sub, Int.mul_one]
        rw [q1, q2]; omega
      rw [hexp]; omega
