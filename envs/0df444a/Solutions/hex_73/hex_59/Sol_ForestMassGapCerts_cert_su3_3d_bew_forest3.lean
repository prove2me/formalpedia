-- Prove2me | solution 1 for ForestMassGapCerts.cert_su3_3d_bew_forest3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:53:16.327338+00:00
-- url     : https://prove2.me/submissions/e0c370c8-300a-46ff-b8c2-7d8d8e098b68

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution :
    checkBEW 3 59 125 3997 2500 7811 12500 2857 20000 false 7 = true := by decide
