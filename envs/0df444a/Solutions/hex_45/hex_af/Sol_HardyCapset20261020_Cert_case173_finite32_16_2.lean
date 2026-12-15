-- Prove2me | solution 2 for HardyCapset20261020.Cert.case173_finite32_16
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:49:01.275311+00:00
-- url     : https://prove2.me/submissions/a7a6d172-3ce9-4db4-8a20-5538e209e0f7

import Definitions.hex_06.hex_11.Def_HardyCapsetCertificate17320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 512+j.val < certificate173.rows.size then rowB certificate173 certificate173.rows[512+j.val]! else true) &&
    (if 512+j.val < certificate173.pool.size then localCoverB certificate173 (512+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
