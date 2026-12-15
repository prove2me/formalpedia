-- Prove2me | solution 2 for HardyCapset20261020.Cert.case059_finite32_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:45:36.843622+00:00
-- url     : https://prove2.me/submissions/c412fcf3-9689-4969-aa41-13d345844457

import Definitions.hex_38.hex_59.Def_HardyCapsetCertificate05920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 224+j.val < certificate059.rows.size then rowB certificate059 certificate059.rows[224+j.val]! else true) &&
    (if 224+j.val < certificate059.pool.size then localCoverB certificate059 (224+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
