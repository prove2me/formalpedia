-- Prove2me | solution 2 for HardyCapset20261020.Cert.case149_finite32_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:44:28.482403+00:00
-- url     : https://prove2.me/submissions/1a3fa3ce-82f1-4ff7-b788-8031be30fa38

import Definitions.hex_c5.hex_66.Def_HardyCapsetCertificate14920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 64+j.val < certificate149.rows.size then rowB certificate149 certificate149.rows[64+j.val]! else true) &&
    (if 64+j.val < certificate149.pool.size then localCoverB certificate149 (64+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
