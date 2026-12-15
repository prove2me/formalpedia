-- Prove2me | solution 2 for HardyCapset20261020.Cert.case149_finite32_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:44:28.092878+00:00
-- url     : https://prove2.me/submissions/2fb830ee-d555-4468-aee2-36f50f8a5bc6

import Definitions.hex_c5.hex_66.Def_HardyCapsetCertificate14920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 192+j.val < certificate149.rows.size then rowB certificate149 certificate149.rows[192+j.val]! else true) &&
    (if 192+j.val < certificate149.pool.size then localCoverB certificate149 (192+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
