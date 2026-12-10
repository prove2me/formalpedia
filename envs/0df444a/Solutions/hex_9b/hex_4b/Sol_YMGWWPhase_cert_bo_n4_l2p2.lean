-- Prove2me | solution 1 for YMGWWPhase.cert_bo_n4_l2p2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:51:46.362616+00:00
-- url     : https://prove2.me/submissions/dc87280f-173f-4c7b-8a0e-3adaffa6fe04

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution : boCertValid 67617 67985 67986 67986 80198 = true := by decide
