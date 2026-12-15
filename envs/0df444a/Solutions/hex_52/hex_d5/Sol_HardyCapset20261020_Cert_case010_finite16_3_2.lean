-- Prove2me | solution 2 for HardyCapset20261020.Cert.case010_finite16_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:46:17.937584+00:00
-- url     : https://prove2.me/submissions/37ff9ffc-e456-49fa-b53b-b394db0de4c0

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 48+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[48+j.val]! else true) &&
    (if 48+j.val < certificate010.pool.size then localCoverB certificate010 (48+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
