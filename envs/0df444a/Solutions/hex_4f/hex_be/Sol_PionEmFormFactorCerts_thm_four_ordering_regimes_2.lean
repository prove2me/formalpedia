-- Prove2me | solution 2 for PionEmFormFactorCerts.thm_four_ordering_regimes
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:06:59.662905+00:00
-- url     : https://prove2.me/submissions/a4f4661c-b61a-46d8-8e57-2af757210d98

import Definitions.hex_68.hex_5b.Def_PionEmFormFactorCerts_805BHS

open PionEmFormFactorCerts
theorem solution : checkFourRegimes = true := by
  decide
