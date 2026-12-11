-- Prove2me | solution 2 for ParityEntropyCodeV3.cert_spectral_and_coordinate_benchmarks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:43:25.924116+00:00
-- url     : https://prove2.me/submissions/93f70286-10e7-44d3-bdac-db8d2cb4d422

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution :
    ((3 : Int) * 2 < 4 * 2 ∧ 4 * 2 < 3 * 4) ∧
    ((3 - 1) * (3 - 1) > 3 ∧ (6 - 3) * (6 - 3) < 3 * 4) ∧
    ((3 : Int) ^ 7 > 2 ^ 4 * 2 ^ 7) := by
  decide
