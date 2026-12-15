-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:42:31.2717+00:00
-- url     : https://prove2.me/submissions/810ac668-f88f-47d9-9e59-684b29fc563e

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 12+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[12+j.val]! else true) &&
    (if 12+j.val < certificate028.pool.size then localCoverB certificate028 (12+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
