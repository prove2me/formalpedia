-- Prove2me | solution 1 for YMPolyakovPhase.cert_deconf_d5_su2_nt4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:08:54.839407+00:00
-- url     : https://prove2.me/submissions/4939edfd-62e9-4e6c-ad26-64e44f4cd03d

import Definitions.hex_0e.hex_4e.Def_PolyakovPhaseCerts_8RE990

open YMPolyakovPhase

theorem solution : deconfCertValid 4 673503 1 43563 4027 = true := by decide
