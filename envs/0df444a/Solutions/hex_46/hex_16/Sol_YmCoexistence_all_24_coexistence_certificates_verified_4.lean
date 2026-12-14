-- Prove2me | solution 4 for YmCoexistence.all_24_coexistence_certificates_verified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:58:44.248385+00:00
-- url     : https://prove2.me/submissions/d63fa1d1-c158-471a-9121-c57e2e83e403

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : allRecordsValid = true := by
  first | rfl | decide
