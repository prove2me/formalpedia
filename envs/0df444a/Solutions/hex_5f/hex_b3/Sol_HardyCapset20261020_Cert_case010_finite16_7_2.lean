-- Prove2me | solution 2 for HardyCapset20261020.Cert.case010_finite16_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:46:17.413125+00:00
-- url     : https://prove2.me/submissions/08cbaa3f-68c0-42b5-b60c-aa93522c29ee

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 112+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[112+j.val]! else true) &&
    (if 112+j.val < certificate010.pool.size then localCoverB certificate010 (112+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
