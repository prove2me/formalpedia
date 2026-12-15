-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_119
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:51:48.425559+00:00
-- url     : https://prove2.me/submissions/e8432ff2-9c86-42fc-baee-9020518b848e

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 476+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[476+j.val]! else true) &&
    (if 476+j.val < certificate028.pool.size then localCoverB certificate028 (476+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
