-- Prove2me | solution 1 for YangMillsZeroFree.cert_su3_4d_L3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:02:09.78816+00:00
-- url     : https://prove2.me/submissions/015c76e4-3c96-4a1c-ba25-761e4a48ae5f

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    checkSU3Cert 9 true
      63717120 5003267 5208 80000000 262000000 1106000000 1326000000 1106000000 = true := by decide +kernel
