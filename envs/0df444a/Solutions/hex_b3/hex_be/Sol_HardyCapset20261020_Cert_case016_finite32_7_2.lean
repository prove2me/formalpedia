-- Prove2me | solution 2 for HardyCapset20261020.Cert.case016_finite32_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:46:59.832418+00:00
-- url     : https://prove2.me/submissions/99f07eb7-236a-474f-b38a-89e29c13d36b

import Definitions.hex_5d.hex_39.Def_HardyCapsetCertificate01620261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 224+j.val < certificate016.rows.size then rowB certificate016 certificate016.rows[224+j.val]! else true) &&
    (if 224+j.val < certificate016.pool.size then localCoverB certificate016 (224+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
