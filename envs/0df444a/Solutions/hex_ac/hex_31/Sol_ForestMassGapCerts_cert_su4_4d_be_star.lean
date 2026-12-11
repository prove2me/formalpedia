-- Prove2me | solution 1 for ForestMassGapCerts.cert_su4_4d_be_star
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:51:03.822098+00:00
-- url     : https://prove2.me/submissions/758315ef-46fc-42e1-b0d8-c8b3bb8549b1

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution :
    4 * 3 * 117 < 16 * 250 ∧ starContracts 4 (cBE_num 117) (cBE_den 4 4 117 250) := by
  unfold cBE_num cBE_den starContracts; decide
