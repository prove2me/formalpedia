-- Prove2me | solution 2 for HardyCapset20261020.Cert.case173_finite32_21
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:49:03.758587+00:00
-- url     : https://prove2.me/submissions/b855f330-db61-436f-ace1-d8c9a6ba0672

import Definitions.hex_06.hex_11.Def_HardyCapsetCertificate17320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 672+j.val < certificate173.rows.size then rowB certificate173 certificate173.rows[672+j.val]! else true) &&
    (if 672+j.val < certificate173.pool.size then localCoverB certificate173 (672+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
