-- Prove2me | solution 2 for HardyCapset20261020.Cert.case143_finite32_11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:49:20.117753+00:00
-- url     : https://prove2.me/submissions/812ca920-ff54-4d5e-941f-78dbcc803a08

import Definitions.hex_12.hex_8d.Def_HardyCapsetCertificate14320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 352+j.val < certificate143.rows.size then rowB certificate143 certificate143.rows[352+j.val]! else true) &&
    (if 352+j.val < certificate143.pool.size then localCoverB certificate143 (352+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
