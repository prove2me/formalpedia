-- Prove2me | solution 2 for HardyCapset20261020.Cert.case010_finite32_13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:51:06.19455+00:00
-- url     : https://prove2.me/submissions/e3ae79fe-2e92-466b-8b53-ce1df96e18bf

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 416+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[416+j.val]! else true) &&
    (if 416+j.val < certificate010.pool.size then localCoverB certificate010 (416+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
