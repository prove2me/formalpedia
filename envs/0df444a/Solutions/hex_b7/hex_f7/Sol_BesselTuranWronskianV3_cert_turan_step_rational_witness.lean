-- Prove2me | solution 1 for BesselTuranWronskianV3.cert_turan_step_rational_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:18:40.536335+00:00
-- url     : https://prove2.me/submissions/183669c9-8883-4bc2-a1e5-f7f6e96a4c44

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution :
    -- mN=1, mD=1, uN=1, uD=3, xN=2, xD=1:
    let Sminus3c : Int := (1 * 1 + 3 * 3) * 2 - 3 * 1 * 3 * 1   -- 20 - 9 = 11
    let Pminus3c : Int := (3 * 3 - 1 * 1) * 2 * 1 - 3 * 1 * 3 * 1  -- 16 - 9 = 7
    Sminus3c = 11 ∧ Pminus3c = 7 ∧ (11 * 7 + 3 * (1 * 3 * 1) * (1 * 3 * 1) = 104) := by
  decide
