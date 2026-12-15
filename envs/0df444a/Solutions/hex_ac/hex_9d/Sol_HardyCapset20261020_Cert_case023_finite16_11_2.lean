-- Prove2me | solution 2 for HardyCapset20261020.Cert.case023_finite16_11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:48:59.593257+00:00
-- url     : https://prove2.me/submissions/fa315b86-b38f-40ad-bbb3-3218a61e31eb

import Definitions.hex_f6.hex_42.Def_HardyCapsetCertificate02320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 176+j.val < certificate023.rows.size then rowB certificate023 certificate023.rows[176+j.val]! else true) &&
    (if 176+j.val < certificate023.pool.size then localCoverB certificate023 (176+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
