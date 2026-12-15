-- Prove2me | solution 2 for HardyCapset20261020.Cert.case011_finite16_10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:50:00.599875+00:00
-- url     : https://prove2.me/submissions/18c75d35-beac-4583-852c-d3b467db6021

import Definitions.hex_e3.hex_67.Def_HardyCapsetCertificate01120261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 160+j.val < certificate011.rows.size then rowB certificate011 certificate011.rows[160+j.val]! else true) &&
    (if 160+j.val < certificate011.pool.size then localCoverB certificate011 (160+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
