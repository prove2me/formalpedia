-- Prove2me | solution 2 for HardyCapset20261020.Cert.case011_finite16_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:46:17.357818+00:00
-- url     : https://prove2.me/submissions/fa4eb851-0972-4691-a377-36ea7a0f1a75

import Definitions.hex_e3.hex_67.Def_HardyCapsetCertificate01120261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 16+j.val < certificate011.rows.size then rowB certificate011 certificate011.rows[16+j.val]! else true) &&
    (if 16+j.val < certificate011.pool.size then localCoverB certificate011 (16+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
