-- Prove2me | solution 2 for YangMillsZeroFree.k6_one_factorization_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:00:11.598592+00:00
-- url     : https://prove2.me/submissions/84470ef8-894f-4d9e-b322-4ba07aec5038

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    k6Factorization.length = 5 ∧ isOneFactorization k6Factorization 6 = true := by
  decide
