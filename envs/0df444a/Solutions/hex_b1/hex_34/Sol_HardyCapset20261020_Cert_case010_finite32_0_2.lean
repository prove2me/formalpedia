-- Prove2me | solution 2 for HardyCapset20261020.Cert.case010_finite32_0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:47:17.909519+00:00
-- url     : https://prove2.me/submissions/a4e12e5f-6ef6-468c-b2cf-145620de9861

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 0+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[0+j.val]! else true) &&
    (if 0+j.val < certificate010.pool.size then localCoverB certificate010 (0+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
