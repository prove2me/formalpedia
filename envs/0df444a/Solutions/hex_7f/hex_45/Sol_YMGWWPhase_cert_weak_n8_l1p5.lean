-- Prove2me | solution 1 for YMGWWPhase.cert_weak_n8_l1p5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:56:10.132505+00:00
-- url     : https://prove2.me/submissions/24ce4e95-98be-4168-b3b3-7da5a9591655

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution : weakCertValid 437012 437013 439492 885782 477476 470003 = true := by decide
