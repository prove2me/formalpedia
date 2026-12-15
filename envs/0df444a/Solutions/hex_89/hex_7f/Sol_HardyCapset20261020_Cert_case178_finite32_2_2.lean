-- Prove2me | solution 2 for HardyCapset20261020.Cert.case178_finite32_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:43:59.495278+00:00
-- url     : https://prove2.me/submissions/9020a22c-cb5a-44a4-8b55-80647d734f34

import Definitions.hex_6a.hex_70.Def_HardyCapsetCertificate17820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 64+j.val < certificate178.rows.size then rowB certificate178 certificate178.rows[64+j.val]! else true) &&
    (if 64+j.val < certificate178.pool.size then localCoverB certificate178 (64+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
