-- Prove2me | solution 2 for YangMillsZeroFree.cert_su3_4d_L3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:02:43.190062+00:00
-- url     : https://prove2.me/submissions/6aa82e0d-1703-4e4f-bac1-4566abd18a2e

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    checkSU3Cert 9 true
      63717120 5003267 5208 80000000 262000000 1106000000 1326000000 1106000000 = true := by
  decide
