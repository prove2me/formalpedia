-- Prove2me | solution 1 for YMGWWPhase.cert_bo_n2_l2p5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:50:45.024664+00:00
-- url     : https://prove2.me/submissions/d7694124-995c-485a-b446-e25f27579880

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution : boCertValid 143196 143607 143608 143608 94144 = true := by decide
