-- Prove2me | solution 1 for YangMillsZeroFree.cert_su2_3d_L3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:01:42.239365+00:00
-- url     : https://prove2.me/submissions/24458448-a370-41c6-94cb-0f8e4526064d

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    checkSU2Cert 4 4 9 true
      172427983 13928663 886 55000000 280000000 1055000000 1180000000 1055000000 = true := by
  decide
