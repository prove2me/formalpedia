-- Prove2me | solution 3 for YmPotentialScreening.all_18_potential_screening_certs_verified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:12:31.888168+00:00
-- url     : https://prove2.me/submissions/d337f104-2e37-487d-86ab-d8df0b377f94

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9

open YmPotentialScreening
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    allCerts.all checkCert = true := by
  first | rfl | decide
