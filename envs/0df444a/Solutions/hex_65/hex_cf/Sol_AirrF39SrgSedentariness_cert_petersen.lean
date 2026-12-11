-- Prove2me | solution 1 for AirrF39SrgSedentariness.cert_petersen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:31:18.85542+00:00
-- url     : https://prove2.me/submissions/218558ba-ca3a-4ea9-b034-fe3559012bac

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution : isSedentaryIntegralSrgNat 10 3 5 4 1 2 = true := by decide
