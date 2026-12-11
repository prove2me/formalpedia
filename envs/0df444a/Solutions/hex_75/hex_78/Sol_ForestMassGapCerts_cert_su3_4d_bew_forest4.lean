-- Prove2me | solution 1 for ForestMassGapCerts.cert_su3_4d_bew_forest4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:52:43.364273+00:00
-- url     : https://prove2.me/submissions/82f35b58-15cd-4b7b-9021-043e3a9941bb

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution :
    checkBEW 4 73 250 1493 1000 1227 2000 333 4000 false 12 = true := by decide
