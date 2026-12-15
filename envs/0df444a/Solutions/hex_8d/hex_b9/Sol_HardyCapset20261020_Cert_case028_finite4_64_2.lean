-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_64
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:47:58.269277+00:00
-- url     : https://prove2.me/submissions/820cbb2a-d7ea-4e8b-a4d3-a47b65444632

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 256+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[256+j.val]! else true) &&
    (if 256+j.val < certificate028.pool.size then localCoverB certificate028 (256+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
