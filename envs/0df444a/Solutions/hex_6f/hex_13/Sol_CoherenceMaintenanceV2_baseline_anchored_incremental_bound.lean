-- Prove2me | solution 1 for CoherenceMaintenanceV2.baseline_anchored_incremental_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:01:01.313484+00:00
-- url     : https://prove2.me/submissions/1388fdd7-d488-4ad6-af39-57f12a57aaac

import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2

theorem solution
    (pMin pDiag kBT_sigma kBT_cDot kBT_sigmaDiag eps : Int)
    (hTier1 : pMin ≥ kBT_sigma)
    (hSplit : kBT_sigma = kBT_cDot + kBT_sigmaDiag)
    (hEff : pDiag ≤ kBT_sigmaDiag + eps) :
    pMin - pDiag ≥ kBT_cDot - eps := by
  omega
