-- Prove2me | solution 1 for ForestMassGapCerts.cert_su2_6d_star
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:50:02.500603+00:00
-- url     : https://prove2.me/submissions/a98c2ab6-7359-4099-a4a1-86b8fea15418

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution    : starContracts 6 2099 40000 := by unfold starContracts; decide
