-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_47
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:48:09.51826+00:00
-- url     : https://prove2.me/submissions/759f2516-a1da-42a7-9dce-8c0c4852cfb8

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 188+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[188+j.val]! else true) &&
    (if 188+j.val < certificate028.pool.size then localCoverB certificate028 (188+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
