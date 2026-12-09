-- Prove2me | solution 1 for Airr_9X2B63.ym85_table1_2d_thermal_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:40:56.060359+00:00
-- url     : https://prove2.me/submissions/7f2f583b-bc00-4351-92e3-f3cf17ef0d3e

import Definitions.hex_b1.hex_dc.Def_ScreeningMassCerts_9X2B63

open Airr_9X2B63

theorem solution : table1Rows.all checkT1 = true := rfl
