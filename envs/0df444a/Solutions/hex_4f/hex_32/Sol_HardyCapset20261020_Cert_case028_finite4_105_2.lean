-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_105
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:52:11.843138+00:00
-- url     : https://prove2.me/submissions/04be01f5-6bf0-4f35-ae54-b6a4b8c9859a

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 420+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[420+j.val]! else true) &&
    (if 420+j.val < certificate028.pool.size then localCoverB certificate028 (420+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
