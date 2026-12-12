-- Prove2me | solution 2 for StrongBMVStabilitySharp.triM_eq_binom
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:45:48.509677+00:00
-- url     : https://prove2.me/submissions/2ab58fb7-651f-4d78-9610-8c8648441def

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
import Theorems.hex_1b.hex_91.Thm_StrongBMVStabilitySharp_sumInt_congr
import Theorems.hex_b8.hex_da.Thm_StrongBMVStabilitySharp_sumInt_succ_front

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m : Nat) : 2 * triM m = (m : Int) * ((m : Int) - 1) := by
  cases m with
  | zero => rfl
  | succ k =>
    induction k with
    | zero => rfl
    | succ r ih =>
      unfold triM at ih ⊢
      have h1 : r + 1 + 1 - 1 = r + 1 := by omega
      have h2 : r + 1 - 1 = r := by omega
      rw [h1]; rw [h2] at ih
      rw [sumInt_succ_front]
      have hshift : sumInt r (fun i => ((r + 1 - (i + 1) : Nat) : Int))
                  = sumInt r (fun i => ((r - i : Nat) : Int)) := by
        apply sumInt_congr; intro i _; congr 1; omega
      rw [hshift]
      have h0 : ((r + 1 - 0 : Nat) : Int) = (r : Int) + 1 := by omega
      rw [h0]
      have hcast1 : ((r + 1 + 1 : Nat) : Int) = (r : Int) + 2 := by omega
      have hcast2 : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      rw [hcast1]; rw [hcast2] at ih
      have hexp1 : ((r : Int) + 2) * ((r : Int) + 2 - 1) = (r : Int) * (r : Int) + 3 * (r : Int) + 2 := by
        have e : (r : Int) + 2 - 1 = (r : Int) + 1 := by omega
        rw [e, Int.add_mul, Int.mul_add, Int.mul_add]; omega
      have hexp2 : ((r : Int) + 1) * ((r : Int) + 1 - 1) = (r : Int) * (r : Int) + (r : Int) := by
        have e : (r : Int) + 1 - 1 = (r : Int) := by omega
        rw [e, Int.add_mul, Int.one_mul]
      rw [hexp1]; rw [hexp2] at ih
      omega
