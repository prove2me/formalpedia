-- Prove2me | solution 1 for StrongBMVStabilitySharp.sum_diag_shift_rev
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:46:21.853291+00:00
-- url     : https://prove2.me/submissions/201b4f31-e6b9-4051-a57b-0a4dc0ea68ca

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
import Theorems.hex_1b.hex_91.Thm_StrongBMVStabilitySharp_sumInt_congr
import Theorems.hex_78.hex_c8.Thm_StrongBMVStabilitySharp_sumInt_reverse
import Theorems.hex_0f.hex_53.Thm_StrongBMVStabilitySharp_sum_diag_shift

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (d : Nat) (f : Nat → Int) :
    sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => f (d - i - j)))
      = sumInt (d + 1) (fun k => ((d + 1 - k : Nat) : Int) * f k) := by
  have hinner : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => f (d - i - j)))
              = sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => f j)) := by
    apply sumInt_congr; intro i _
    exact sumInt_reverse (d - i + 1) f
  rw [hinner, sum_diag_shift]
