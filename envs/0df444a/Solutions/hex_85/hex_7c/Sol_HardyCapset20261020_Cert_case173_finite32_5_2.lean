-- Prove2me | solution 2 for HardyCapset20261020.Cert.case173_finite32_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:43:59.87658+00:00
-- url     : https://prove2.me/submissions/5ee999e4-bdb7-4252-9fbd-ef094d2f6c6b

import Definitions.hex_06.hex_11.Def_HardyCapsetCertificate17320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 160+j.val < certificate173.rows.size then rowB certificate173 certificate173.rows[160+j.val]! else true) &&
    (if 160+j.val < certificate173.pool.size then localCoverB certificate173 (160+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
