-- Prove2me | solution 1 for StrongBMVStabilitySharp.sumInt_reverse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:45:09.128435+00:00
-- url     : https://prove2.me/submissions/57c80303-96c4-422e-b3bc-b96b2a9ce534

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
import Theorems.hex_1b.hex_91.Thm_StrongBMVStabilitySharp_sumInt_congr
import Theorems.hex_b8.hex_da.Thm_StrongBMVStabilitySharp_sumInt_succ_front

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => f (n - 1 - i)) = sumInt n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumInt_succ_front]
    simp only [sumInt]
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0]
    have hshift : sumInt k (fun i => f (k + 1 - 1 - (i + 1))) = sumInt k (fun i => f (k - 1 - i)) := by
      apply sumInt_congr
      intro i hi
      have heq : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
      rw [heq]
    rw [hshift, ih]
    omega
