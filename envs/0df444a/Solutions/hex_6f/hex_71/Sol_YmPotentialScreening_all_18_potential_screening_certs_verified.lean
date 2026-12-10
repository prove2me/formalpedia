-- Prove2me | solution 1 for YmPotentialScreening.all_18_potential_screening_certs_verified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:33:00.107841+00:00
-- url     : https://prove2.me/submissions/c14c2b91-0f31-4b6f-baf9-a3bfba4f0db9

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9

open YmPotentialScreening

theorem solution :
    allCerts.all checkCert = true := by
  decide
