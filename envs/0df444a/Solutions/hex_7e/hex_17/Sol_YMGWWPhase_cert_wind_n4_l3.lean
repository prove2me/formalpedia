-- Prove2me | solution 1 for YMGWWPhase.cert_wind_n4_l3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:54:17.910306+00:00
-- url     : https://prove2.me/submissions/ae229ecf-0291-46e9-b4ca-8a1f5bcb4980

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution : windCertValid 111064 111065 121749 121750 10685 10686 137239 137240 = true := by decide
