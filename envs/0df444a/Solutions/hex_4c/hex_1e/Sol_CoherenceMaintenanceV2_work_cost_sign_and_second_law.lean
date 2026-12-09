-- Prove2me | solution 1 for CoherenceMaintenanceV2.work_cost_sign_and_second_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:00:09.20821+00:00
-- url     : https://prove2.me/submissions/b260d10d-e183-4b3d-92cc-37bda4edbba1

import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2

theorem solution
    (sS sW sS' sB' sW' iMulti : Int)
    (hInv : sS' + sB' + sW' + iMulti = sS + sW)
    (hB : sB' ≥ 0)
    (hI : iMulti ≥ 0) :
    (sW - sW') ≥ (sS' - sS) := by
  omega
