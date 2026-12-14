-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:11:05.09183+00:00
-- url     : https://prove2.me/submissions/84b4e327-8f0a-4c98-9878-cfa154f69bf2

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 32+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[32+j.val]! else true) &&
    (if 32+j.val < certificate028.pool.size then localCoverB certificate028 (32+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
