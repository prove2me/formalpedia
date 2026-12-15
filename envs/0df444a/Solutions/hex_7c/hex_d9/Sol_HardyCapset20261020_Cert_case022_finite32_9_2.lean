-- Prove2me | solution 2 for HardyCapset20261020.Cert.case022_finite32_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:51:05.504136+00:00
-- url     : https://prove2.me/submissions/dfefe139-4f35-44a5-bea7-8af3910d323b

import Definitions.hex_1c.hex_65.Def_HardyCapsetCertificate02220261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 288+j.val < certificate022.rows.size then rowB certificate022 certificate022.rows[288+j.val]! else true) &&
    (if 288+j.val < certificate022.pool.size then localCoverB certificate022 (288+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
