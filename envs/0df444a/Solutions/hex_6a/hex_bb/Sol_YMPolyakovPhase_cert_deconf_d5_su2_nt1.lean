-- Prove2me | solution 1 for YMPolyakovPhase.cert_deconf_d5_su2_nt1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:08:22.008271+00:00
-- url     : https://prove2.me/submissions/e718c38d-ab8d-4f5c-aa93-58acd3b456aa

import Definitions.hex_0e.hex_4e.Def_PolyakovPhaseCerts_8RE990

open YMPolyakovPhase

theorem solution : deconfCertValid 4 673503 1 43563 4027 = true := by decide
