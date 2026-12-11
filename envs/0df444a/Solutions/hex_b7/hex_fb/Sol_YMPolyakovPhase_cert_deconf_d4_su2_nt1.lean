-- Prove2me | solution 1 for YMPolyakovPhase.cert_deconf_d4_su2_nt1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:07:37.045551+00:00
-- url     : https://prove2.me/submissions/9f2b2969-ad80-4af3-9e1a-b2eaa3ed0b76

import Definitions.hex_0e.hex_4e.Def_PolyakovPhaseCerts_8RE990

open YMPolyakovPhase

theorem solution : deconfCertValid 3 583918 1 51476 3263 = true := by decide
