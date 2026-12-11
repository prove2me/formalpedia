-- Prove2me | solution 1 for YangMillsZeroFree.k4_one_factorization_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:59:10.06702+00:00
-- url     : https://prove2.me/submissions/bc42eb5c-8e9b-41f3-8878-2886df7061ce

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    k4Factorization.length = 3 ∧ isOneFactorization k4Factorization 4 = true := by
  decide +kernel
