-- Prove2me | solution 1 for StrongBMVStabilitySharp.l2_palindromic_peak_second_diff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:49:04.671324+00:00
-- url     : https://prove2.me/submissions/5a65bc55-fcb5-4f1d-8f18-5195204a1a0e

import Mathlib
import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5
theorem solution (m : Int) :
    2 * dNum m (m - 4) - 2 * dNum m (m - 3)
      = -10 * m * (m - 2) * (m - 1) * (3 * m + 7) := by
  unfold dNum; ring
