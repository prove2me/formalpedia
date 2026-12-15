-- Prove2me | solution 2 for HardyCapset20261020.Cert.case143_finite32_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:44:59.099529+00:00
-- url     : https://prove2.me/submissions/bd6cf6c9-a960-4f54-882f-748fd51d5719

import Definitions.hex_12.hex_8d.Def_HardyCapsetCertificate14320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 160+j.val < certificate143.rows.size then rowB certificate143 certificate143.rows[160+j.val]! else true) &&
    (if 160+j.val < certificate143.pool.size then localCoverB certificate143 (160+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
