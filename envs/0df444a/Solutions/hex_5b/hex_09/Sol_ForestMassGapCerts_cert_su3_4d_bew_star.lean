-- Prove2me | solution 1 for ForestMassGapCerts.cert_su3_4d_bew_star
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:52:59.773678+00:00
-- url     : https://prove2.me/submissions/a263443b-5ac8-46be-a43a-4b772a039dd1

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution :
    checkBEW 4 611 2000 777 500 3101 5000 4511 50000 true 0 = true := by decide
