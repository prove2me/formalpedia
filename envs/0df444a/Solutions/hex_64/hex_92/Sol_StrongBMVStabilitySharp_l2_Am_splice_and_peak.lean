-- Prove2me | solution 1 for StrongBMVStabilitySharp.l2_Am_splice_and_peak
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:48:54.149269+00:00
-- url     : https://prove2.me/submissions/b4c7d169-1843-4006-820b-5f938eecd16a

import Mathlib
import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5
theorem solution (m : Int) :
    aNum m (m - 3) = binom5Num (m - 3) ∧
    binom5Num (m - 4) - 2 * binom5Num (m - 3) + aNum m (m - 4)
      = -40 * m * (m - 1) * (m - 2) := by
  unfold aNum binom5Num; constructor <;> ring
