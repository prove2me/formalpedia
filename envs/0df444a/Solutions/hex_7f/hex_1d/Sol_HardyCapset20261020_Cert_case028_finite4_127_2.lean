-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_127
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:51:47.862638+00:00
-- url     : https://prove2.me/submissions/8ce2c389-c0a7-47d9-a2d8-1c3e742d9286

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 508+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[508+j.val]! else true) &&
    (if 508+j.val < certificate028.pool.size then localCoverB certificate028 (508+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
