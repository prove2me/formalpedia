-- Prove2me | solution 2 for HardyCapset20261020.Cert.case011_finite16_23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:49:46.199653+00:00
-- url     : https://prove2.me/submissions/861ef127-56dc-448a-b4e5-b9c3832620ea

import Definitions.hex_e3.hex_67.Def_HardyCapsetCertificate01120261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 368+j.val < certificate011.rows.size then rowB certificate011 certificate011.rows[368+j.val]! else true) &&
    (if 368+j.val < certificate011.pool.size then localCoverB certificate011 (368+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
