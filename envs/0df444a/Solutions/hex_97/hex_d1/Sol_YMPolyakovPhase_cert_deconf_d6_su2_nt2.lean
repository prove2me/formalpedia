-- Prove2me | solution 1 for YMPolyakovPhase.cert_deconf_d6_su2_nt2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:09:17.788468+00:00
-- url     : https://prove2.me/submissions/35b00d2c-5dc0-4578-84db-59ac5683a9cf

import Definitions.hex_0e.hex_4e.Def_PolyakovPhaseCerts_8RE990

open YMPolyakovPhase

theorem solution : deconfCertValid 5 721237 1 32876 5058 = true := by decide
