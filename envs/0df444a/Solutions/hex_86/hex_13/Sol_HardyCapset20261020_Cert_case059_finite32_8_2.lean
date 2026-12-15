-- Prove2me | solution 2 for HardyCapset20261020.Cert.case059_finite32_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:45:37.900786+00:00
-- url     : https://prove2.me/submissions/35a42f29-ef60-4f99-baf6-a8ae3ed6df20

import Definitions.hex_38.hex_59.Def_HardyCapsetCertificate05920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 256+j.val < certificate059.rows.size then rowB certificate059 certificate059.rows[256+j.val]! else true) &&
    (if 256+j.val < certificate059.pool.size then localCoverB certificate059 (256+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
