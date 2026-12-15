-- Prove2me | solution 2 for HardyCapset20261020.Cert.case017_finite32_0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:46:59.761818+00:00
-- url     : https://prove2.me/submissions/439d82d0-b146-4247-9087-4d5852d1aeea

import Definitions.hex_fc.hex_2f.Def_HardyCapsetCertificate01720261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 0+j.val < certificate017.rows.size then rowB certificate017 certificate017.rows[0+j.val]! else true) &&
    (if 0+j.val < certificate017.pool.size then localCoverB certificate017 (0+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
