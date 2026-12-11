-- Prove2me | solution 1 for YangMillsZeroFree.cert_su2_4d_L3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:01:09.003905+00:00
-- url     : https://prove2.me/submissions/e81e8d5c-f3fb-406f-8bd5-92f00864c3f1

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    checkSU2Cert 6 12 9 true
      95313703 4308102 28 60000000 265000000 1096000000 1276000000 1096000000 = true := by
  decide
