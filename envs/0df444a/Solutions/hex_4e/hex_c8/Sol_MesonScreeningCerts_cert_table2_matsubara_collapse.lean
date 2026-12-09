-- Prove2me | solution 1 for MesonScreeningCerts.cert_table2_matsubara_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:03:32.049667+00:00
-- url     : https://prove2.me/submissions/c2fb4dbe-3c5a-42aa-b067-594aed46eeb1

import Definitions.hex_ee.hex_14.Def_MesonScreeningCerts_8ZF8V2

open MesonScreeningCerts

theorem solution :
    checkT2Nt4Mono table2 = true := by rfl
