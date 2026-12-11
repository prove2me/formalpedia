-- Prove2me | solution 1 for ForestMassGapCerts.cert_su6_4d_be_star
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:51:36.79963+00:00
-- url     : https://prove2.me/submissions/673c8aad-d5c9-4146-9c08-ef7052e6061a

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution :
    4 * 3 * 1053 < 36 * 1000 ∧ starContracts 4 (cBE_num 1053) (cBE_den 6 4 1053 1000) := by
  unfold cBE_num cBE_den starContracts; decide
