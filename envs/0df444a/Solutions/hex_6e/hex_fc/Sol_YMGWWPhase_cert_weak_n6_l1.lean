-- Prove2me | solution 1 for YMGWWPhase.cert_weak_n6_l1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:55:19.642381+00:00
-- url     : https://prove2.me/submissions/e687a550-95cb-4980-8b16-3fc07971b786

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution : weakCertValid 897108 897109 903426 1346264 290094 287682 = true := by decide
