-- Prove2me | solution 2 for HardyCapset20261020.Cert.case016_finite32_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:47:00.182198+00:00
-- url     : https://prove2.me/submissions/1960cc0a-4381-4212-85fd-089142cc7000

import Definitions.hex_5d.hex_39.Def_HardyCapsetCertificate01620261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 160+j.val < certificate016.rows.size then rowB certificate016 certificate016.rows[160+j.val]! else true) &&
    (if 160+j.val < certificate016.pool.size then localCoverB certificate016 (160+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
