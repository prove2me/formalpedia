-- Prove2me | solution 2 for HardyCapset20261020.Cert.case010_finite16_36
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:50:00.447177+00:00
-- url     : https://prove2.me/submissions/cd3675ee-64a4-4a0f-a3b2-bf3aa0048208

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 576+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[576+j.val]! else true) &&
    (if 576+j.val < certificate010.pool.size then localCoverB certificate010 (576+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
