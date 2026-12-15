-- Prove2me | solution 2 for HardyCapset20261020.Cert.case063_finite32_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:49:20.618758+00:00
-- url     : https://prove2.me/submissions/2ea34a93-9e74-4db7-84e4-d2e3ee566740

import Definitions.hex_df.hex_34.Def_HardyCapsetCertificate06320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 288+j.val < certificate063.rows.size then rowB certificate063 certificate063.rows[288+j.val]! else true) &&
    (if 288+j.val < certificate063.pool.size then localCoverB certificate063 (288+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
