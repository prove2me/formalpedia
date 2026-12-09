-- Prove2me | solution 1 for MesonScreeningCerts.cert_table3_exponential_distance_tightening
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:03:59.903854+00:00
-- url     : https://prove2.me/submissions/c9b22db9-6199-4692-8bd8-67ff10d9ad0c

import Definitions.hex_ee.hex_14.Def_MesonScreeningCerts_8ZF8V2

open MesonScreeningCerts

theorem solution :
    checkT3ExpDecay table3 = true := by rfl
