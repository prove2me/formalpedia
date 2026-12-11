-- Prove2me | solution 1 for ParityEntropyCodeV3.cert_spectral_and_coordinate_benchmarks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:08:23.519726+00:00
-- url     : https://prove2.me/submissions/2cd225f9-e768-4885-858d-4768885b03a9

import Mathlib
import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution :
    ((3 : Int) * 2 < 4 * 2 ∧ 4 * 2 < 3 * 4) ∧
    ((3 - 1) * (3 - 1) > 3 ∧ (6 - 3) * (6 - 3) < 3 * 4) ∧
    ((3 : Int) ^ 7 > 2 ^ 4 * 2 ^ 7) := by
  norm_num
