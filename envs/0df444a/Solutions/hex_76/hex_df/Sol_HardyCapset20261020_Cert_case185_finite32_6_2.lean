-- Prove2me | solution 2 for HardyCapset20261020.Cert.case185_finite32_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:42:31.902609+00:00
-- url     : https://prove2.me/submissions/289f26d1-3329-4def-b224-bf017ac3eb77

import Definitions.hex_59.hex_43.Def_HardyCapsetCertificate18520261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 192+j.val < certificate185.rows.size then rowB certificate185 certificate185.rows[192+j.val]! else true) &&
    (if 192+j.val < certificate185.pool.size then localCoverB certificate185 (192+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
