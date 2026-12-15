-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_86
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:47:37.743574+00:00
-- url     : https://prove2.me/submissions/6f5b9d69-303f-4ee2-abc0-db2a85fee89f

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 344+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[344+j.val]! else true) &&
    (if 344+j.val < certificate028.pool.size then localCoverB certificate028 (344+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
