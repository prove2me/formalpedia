-- Prove2me | solution 2 for HardyCapset20261020.Cert.case143_finite32_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:44:58.992773+00:00
-- url     : https://prove2.me/submissions/80e62328-6df4-4e2d-9317-059ad12e05c2

import Definitions.hex_12.hex_8d.Def_HardyCapsetCertificate14320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 64+j.val < certificate143.rows.size then rowB certificate143 certificate143.rows[64+j.val]! else true) &&
    (if 64+j.val < certificate143.pool.size then localCoverB certificate143 (64+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
