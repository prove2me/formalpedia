-- Prove2me | solution 2 for HardyCapset20261020.Cert.case022_finite32_0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:46:59.167719+00:00
-- url     : https://prove2.me/submissions/37da3b75-07cc-47d7-ba24-2b3aa1024ca3

import Definitions.hex_1c.hex_65.Def_HardyCapsetCertificate02220261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 0+j.val < certificate022.rows.size then rowB certificate022 certificate022.rows[0+j.val]! else true) &&
    (if 0+j.val < certificate022.pool.size then localCoverB certificate022 (0+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
