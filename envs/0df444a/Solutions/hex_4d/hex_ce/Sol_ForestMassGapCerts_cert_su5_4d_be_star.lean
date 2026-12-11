-- Prove2me | solution 1 for ForestMassGapCerts.cert_su5_4d_be_star
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:51:20.356924+00:00
-- url     : https://prove2.me/submissions/7cde04ac-2ade-42fa-82a1-fd4d93e86987

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution :
    4 * 3 * 731 < 25 * 1000 ∧ starContracts 4 (cBE_num 731) (cBE_den 5 4 731 1000) := by
  unfold cBE_num cBE_den starContracts; decide
