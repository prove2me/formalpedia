-- Prove2me | solution 2 for YangMillsZeroFree.k4_one_factorization_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:59:54.605726+00:00
-- url     : https://prove2.me/submissions/33ba674f-dacf-4873-a72a-8849f649a31e

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    k4Factorization.length = 3 ∧ isOneFactorization k4Factorization 4 = true := by
  decide
