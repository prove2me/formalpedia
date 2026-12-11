-- Prove2me | solution 1 for ForestMassGapCerts.cert_su3_5d_be_star
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:51:53.561052+00:00
-- url     : https://prove2.me/submissions/52648a4b-bbf7-40bf-81f6-e9422d5aa921

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution :
    4 * 4 * 39 < 9 * 200 ∧ starContracts 5 (cBE_num 39) (cBE_den 3 5 39 200) := by
  unfold cBE_num cBE_den starContracts; decide
