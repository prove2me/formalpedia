-- Prove2me | solution 2 for HardyCapset20261020.Cert.case029_finite32_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:45:57.705769+00:00
-- url     : https://prove2.me/submissions/73b9fef8-ecb2-44b5-9552-ae366b3e99bb

import Definitions.hex_bc.hex_1f.Def_HardyCapsetCertificate02920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 160+j.val < certificate029.rows.size then rowB certificate029 certificate029.rows[160+j.val]! else true) &&
    (if 160+j.val < certificate029.pool.size then localCoverB certificate029 (160+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
