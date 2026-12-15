-- Prove2me | solution 2 for HardyCapset20261020.Cert.case017_finite32_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:47:00.11164+00:00
-- url     : https://prove2.me/submissions/5e36cd97-e5dc-495e-b5c6-244281c80142

import Definitions.hex_fc.hex_2f.Def_HardyCapsetCertificate01720261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 96+j.val < certificate017.rows.size then rowB certificate017 certificate017.rows[96+j.val]! else true) &&
    (if 96+j.val < certificate017.pool.size then localCoverB certificate017 (96+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
