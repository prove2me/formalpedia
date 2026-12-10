-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.creutz_ratio_zero_in_perimeter_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:59:08.769241+00:00
-- url     : https://prove2.me/submissions/50a0f8f4-4d8c-43ec-8f8c-0f1aa8109795

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP
import Theorems.hex_f6.hex_8a.Thm_LgtRecoverabilityWilsonV2_creutz_ratio_exact_perimeter_cancellation

open LgtRecoverabilityWilsonV2

theorem solution (c0 mu R T : Int) :
    negLogWilson c0 mu 0 R T + negLogWilson c0 mu 0 (R - 1) (T - 1)
    - negLogWilson c0 mu 0 R (T - 1) - negLogWilson c0 mu 0 (R - 1) T = 0 :=
  creutz_ratio_exact_perimeter_cancellation c0 mu 0 R T
