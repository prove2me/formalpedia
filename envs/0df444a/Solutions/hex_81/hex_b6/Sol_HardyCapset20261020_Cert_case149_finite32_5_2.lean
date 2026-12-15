-- Prove2me | solution 2 for HardyCapset20261020.Cert.case149_finite32_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:44:27.93347+00:00
-- url     : https://prove2.me/submissions/a767673a-107c-4f2b-80f5-0fc5c1a5a24d

import Definitions.hex_c5.hex_66.Def_HardyCapsetCertificate14920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 160+j.val < certificate149.rows.size then rowB certificate149 certificate149.rows[160+j.val]! else true) &&
    (if 160+j.val < certificate149.pool.size then localCoverB certificate149 (160+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
