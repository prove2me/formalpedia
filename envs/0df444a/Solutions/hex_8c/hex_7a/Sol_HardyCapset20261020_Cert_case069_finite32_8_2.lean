-- Prove2me | solution 2 for HardyCapset20261020.Cert.case069_finite32_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:44:59.533407+00:00
-- url     : https://prove2.me/submissions/c0ec9ed3-b325-4c73-af8a-a100fec8704c

import Definitions.hex_ae.hex_f7.Def_HardyCapsetCertificate06920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 256+j.val < certificate069.rows.size then rowB certificate069 certificate069.rows[256+j.val]! else true) &&
    (if 256+j.val < certificate069.pool.size then localCoverB certificate069 (256+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
