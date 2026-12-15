-- Prove2me | solution 2 for HardyCapset20261020.Cert.case022_finite32_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:46:18.011632+00:00
-- url     : https://prove2.me/submissions/651b2165-9b03-4c3c-9df3-abbfe98fc76b

import Definitions.hex_1c.hex_65.Def_HardyCapsetCertificate02220261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 160+j.val < certificate022.rows.size then rowB certificate022 certificate022.rows[160+j.val]! else true) &&
    (if 160+j.val < certificate022.pool.size then localCoverB certificate022 (160+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
