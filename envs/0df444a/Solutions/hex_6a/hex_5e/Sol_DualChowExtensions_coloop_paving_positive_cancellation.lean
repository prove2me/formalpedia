-- Prove2me | solution 1 for DualChowExtensions.coloop_paving_positive_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:10:41.619297+00:00
-- url     : https://prove2.me/submissions/de21e2f5-3cda-4af4-bf89-80d6ef8d9a8d

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (V_prev C_n S_H : Int) :
    (V_prev + (C_n - S_H)) + S_H = V_prev + C_n := by
  omega
