-- Prove2me | solution 2 for HardyCapset20261020.Cert.case010_finite16_28
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:50:01.235389+00:00
-- url     : https://prove2.me/submissions/07200b3c-bf6f-4209-80ba-e6385d48ea21

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 448+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[448+j.val]! else true) &&
    (if 448+j.val < certificate010.pool.size then localCoverB certificate010 (448+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
