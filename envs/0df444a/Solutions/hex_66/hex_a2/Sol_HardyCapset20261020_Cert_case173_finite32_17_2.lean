-- Prove2me | solution 2 for HardyCapset20261020.Cert.case173_finite32_17
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:49:02.742851+00:00
-- url     : https://prove2.me/submissions/3c87763a-853a-4a7c-8020-c2f9b17bbada

import Definitions.hex_06.hex_11.Def_HardyCapsetCertificate17320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 544+j.val < certificate173.rows.size then rowB certificate173 certificate173.rows[544+j.val]! else true) &&
    (if 544+j.val < certificate173.pool.size then localCoverB certificate173 (544+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
