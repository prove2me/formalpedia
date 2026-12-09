-- Prove2me | solution 1 for MesonScreeningCerts.cert_table1_combes_thomas
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:02:58.757902+00:00
-- url     : https://prove2.me/submissions/ac318461-fc78-4446-9b4a-9850033637da

import Definitions.hex_ee.hex_14.Def_MesonScreeningCerts_8ZF8V2

open MesonScreeningCerts

theorem solution :
    table1.all checkT1Row && checkT1Dec table1 = true := by rfl
