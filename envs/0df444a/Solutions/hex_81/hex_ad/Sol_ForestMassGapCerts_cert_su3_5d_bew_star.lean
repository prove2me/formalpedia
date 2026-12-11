-- Prove2me | solution 1 for ForestMassGapCerts.cert_su3_5d_bew_star
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:53:32.89718+00:00
-- url     : https://prove2.me/submissions/847adf61-6865-4c62-b0c6-c95aee026df0

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution :
    checkBEW 5 113 500 307 200 3091 5000 661 10000 true 0 = true := by decide
