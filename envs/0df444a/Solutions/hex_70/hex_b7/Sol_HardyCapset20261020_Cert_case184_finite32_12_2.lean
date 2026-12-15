-- Prove2me | solution 2 for HardyCapset20261020.Cert.case184_finite32_12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:48:33.789677+00:00
-- url     : https://prove2.me/submissions/f78123af-937c-4b65-8f1f-d8c3fdd5a55f

import Definitions.hex_aa.hex_f7.Def_HardyCapsetCertificate18420261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 384+j.val < certificate184.rows.size then rowB certificate184 certificate184.rows[384+j.val]! else true) &&
    (if 384+j.val < certificate184.pool.size then localCoverB certificate184 (384+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
