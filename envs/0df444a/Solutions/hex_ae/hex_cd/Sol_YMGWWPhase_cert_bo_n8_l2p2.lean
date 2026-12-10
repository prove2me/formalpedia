-- Prove2me | solution 1 for YMGWWPhase.cert_bo_n8_l2p2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:52:31.308106+00:00
-- url     : https://prove2.me/submissions/9830b400-9095-48d9-95d1-585bd7302358

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution : boCertValid 12419 12469 12470 12470 79236 = true := by decide
