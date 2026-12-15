-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_44
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:48:09.586559+00:00
-- url     : https://prove2.me/submissions/af7ee5fa-6020-4070-bc3c-f7b7af9bb1e3

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 176+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[176+j.val]! else true) &&
    (if 176+j.val < certificate028.pool.size then localCoverB certificate028 (176+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
