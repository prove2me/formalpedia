-- Prove2me | solution 2 for HardyCapset20261020.Cert.case010_finite16_18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:50:41.97931+00:00
-- url     : https://prove2.me/submissions/947aabd4-1393-4348-8183-a903c3921d92

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 288+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[288+j.val]! else true) &&
    (if 288+j.val < certificate010.pool.size then localCoverB certificate010 (288+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
