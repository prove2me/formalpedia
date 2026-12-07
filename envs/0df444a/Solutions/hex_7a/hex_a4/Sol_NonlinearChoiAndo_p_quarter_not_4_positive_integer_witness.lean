-- Prove2me | solution 1 for NonlinearChoiAndo.p_quarter_not_4_positive_integer_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:21:24.489627+00:00
-- url     : https://prove2.me/submissions/1bcf0d60-8327-423a-b1ab-a126ddced7f7

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution :
    dupSumAll dupPairS = 18 ∧
    dupSumAll dupPairJ = -6 ∧
    dupSumAll dupPairS + 4 * dupSumAll dupPairJ = -6 ∧
    dupSumAll dupPairS + 4 * dupSumAll dupPairJ < 0 ∧
    dupSumAll dupPairS + 3 * dupSumAll dupPairJ = 0 := by
  decide
