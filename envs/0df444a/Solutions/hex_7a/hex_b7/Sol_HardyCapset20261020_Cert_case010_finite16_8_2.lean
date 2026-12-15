-- Prove2me | solution 2 for HardyCapset20261020.Cert.case010_finite16_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:46:17.430587+00:00
-- url     : https://prove2.me/submissions/2dcf835a-0285-4d12-a26f-dce7a66e0a91

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 128+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[128+j.val]! else true) &&
    (if 128+j.val < certificate010.pool.size then localCoverB certificate010 (128+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
