-- Prove2me | solution 1 for YangMillsZeroFree.cert_su3_4d_nocube
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:02:26.740092+00:00
-- url     : https://prove2.me/submissions/aa5c1818-469e-4729-9647-ebaa8c097684

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    checkSU3Cert 6 false
      56864280 4007214 2581 99000000 329000000 1076000000 1278000000 1076000000 = true := by
  decide
