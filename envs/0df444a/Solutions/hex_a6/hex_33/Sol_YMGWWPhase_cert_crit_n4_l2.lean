-- Prove2me | solution 1 for YMGWWPhase.cert_crit_n4_l2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:56:26.88753+00:00
-- url     : https://prove2.me/submissions/03353502-1245-43e9-a8f8-e12b716caa1b

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution : weakCertValid 248544 248545 250000 684008 716146 693147 = true := by decide
