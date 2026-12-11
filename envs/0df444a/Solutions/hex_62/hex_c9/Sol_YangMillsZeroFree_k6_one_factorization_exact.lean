-- Prove2me | solution 1 for YangMillsZeroFree.k6_one_factorization_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:59:11.073165+00:00
-- url     : https://prove2.me/submissions/dee84453-9c05-4cc1-8e91-c8abb3563bec

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    k6Factorization.length = 5 ∧ isOneFactorization k6Factorization 6 = true := by
  decide +kernel
