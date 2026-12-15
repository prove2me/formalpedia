-- Prove2me | solution 2 for HardyCapset20261020.Cert.case010_finite16_29
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:50:01.262475+00:00
-- url     : https://prove2.me/submissions/0cc1a323-d703-4e3c-aaaf-b85450fd3594

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 464+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[464+j.val]! else true) &&
    (if 464+j.val < certificate010.pool.size then localCoverB certificate010 (464+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
