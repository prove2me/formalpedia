-- Prove2me | solution 2 for HardyCapset20261020.Cert.case069_finite32_13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:49:20.304173+00:00
-- url     : https://prove2.me/submissions/245801dc-df3c-4be9-929b-97b863d14bb7

import Definitions.hex_ae.hex_f7.Def_HardyCapsetCertificate06920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 416+j.val < certificate069.rows.size then rowB certificate069 certificate069.rows[416+j.val]! else true) &&
    (if 416+j.val < certificate069.pool.size then localCoverB certificate069 (416+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
