-- Prove2me | solution 1 for MesonScreeningCerts.cert_table3_exact_rational_kappa_and_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:03:48.555288+00:00
-- url     : https://prove2.me/submissions/1e9ca5cc-aeaa-4d8c-b26d-281076a12812

import Definitions.hex_ee.hex_14.Def_MesonScreeningCerts_8ZF8V2

open MesonScreeningCerts

theorem solution :
    table3.all checkT3Row = true := by rfl
