-- Prove2me | solution 1 for AirrF39SrgSedentariness.cert_cocktail_K4x2_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:33:58.505827+00:00
-- url     : https://prove2.me/submissions/cf2d821a-a597-44d7-872e-dd520bcef6b3

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution : isSedentaryIntegralSrgNat 8   6   4  3 0 2 = false := by decide
