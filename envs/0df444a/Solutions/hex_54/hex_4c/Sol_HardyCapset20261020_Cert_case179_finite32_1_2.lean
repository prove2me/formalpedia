-- Prove2me | solution 2 for HardyCapset20261020.Cert.case179_finite32_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:43:27.149183+00:00
-- url     : https://prove2.me/submissions/2f11c404-b1cb-4cb5-bd68-6e9fe796533c

import Definitions.hex_6e.hex_c2.Def_HardyCapsetCertificate17920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 32+j.val < certificate179.rows.size then rowB certificate179 certificate179.rows[32+j.val]! else true) &&
    (if 32+j.val < certificate179.pool.size then localCoverB certificate179 (32+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
