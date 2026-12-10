-- Prove2me | solution 1 for Immanant3CycleRG.staircase_C2_eq_four_c_cm1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:57:12.078512+00:00
-- url     : https://prove2.me/submissions/56b9339c-025a-4080-beed-3d4a5e8079be

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5
import Theorems.hex_94.hex_12.Thm_Immanant3CycleRG_two_mul_tri

open Immanant3CycleRG

theorem solution (r : Nat) :
    (r : Int) * ((r : Int) - 1) * ((r : Int) + 1) * ((r : Int) + 2) =
    4 * (tri r : Int) * ((tri r : Int) - 1) := by
  have h2n : 2 * tri r = r * (r + 1) := two_mul_tri r
  have h2 : (2 : Int) * (tri r : Int) = (r : Int) * ((r : Int) + 1) := by
    have := congrArg (fun x : Nat => (x : Int)) h2n
    simpa [Int.natCast_mul, Int.natCast_add] using this
  have hsub : (2 : Int) * (tri r : Int) - 2 = ((r : Int) - 1) * ((r : Int) + 2) := by
    rw [h2]
    have hL : (r : Int) * ((r : Int) + 1) = (r : Int) * (r : Int) + (r : Int) := by
      rw [Int.mul_add, Int.mul_one]
    have hR : ((r : Int) - 1) * ((r : Int) + 2) = (r : Int) * (r : Int) + (r : Int) - 2 := by
      rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_comm (r : Int) 2]
      omega
    rw [hL, hR]
  have hLHS : (r : Int) * ((r : Int) - 1) * ((r : Int) + 1) * ((r : Int) + 2) =
      ((r : Int) * ((r : Int) + 1)) * (((r : Int) - 1) * ((r : Int) + 2)) := by
    rw [Int.mul_assoc ((r : Int) * ((r : Int) - 1)) ((r : Int) + 1) ((r : Int) + 2)]
    rw [Int.mul_assoc (r : Int) ((r : Int) - 1) (((r : Int) + 1) * ((r : Int) + 2))]
    rw [← Int.mul_assoc ((r : Int) - 1) ((r : Int) + 1) ((r : Int) + 2)]
    rw [Int.mul_comm ((r : Int) - 1) ((r : Int) + 1)]
    rw [Int.mul_assoc ((r : Int) + 1) ((r : Int) - 1) ((r : Int) + 2)]
    rw [← Int.mul_assoc (r : Int) ((r : Int) + 1) (((r : Int) - 1) * ((r : Int) + 2))]
  rw [hLHS, ← h2, ← hsub]
  have hRHS : (2 * (tri r : Int)) * (2 * (tri r : Int) - 2) =
      4 * (tri r : Int) * ((tri r : Int) - 1) := by
    have hfac : (2 : Int) * (tri r : Int) - 2 = 2 * ((tri r : Int) - 1) := by omega
    rw [hfac, ← Int.mul_assoc, Int.mul_assoc 2 (tri r : Int) 2,
        Int.mul_comm (tri r : Int) 2, ← Int.mul_assoc 2 2 (tri r : Int)]
    rfl
  exact hRHS
