-- Prove2me | solution 1 for OAI.QuantitativeVanDerWaerden.bound_lt_one_eighth
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-13T09:27:52.082352+00:00
-- url     : https://prove2.me/submissions/b139d316-a456-4e52-a097-5fde147f30b4

import Definitions.hex_ab.hex_2b.Def_VSubmissionRecordFixedCoefficient2
import Theorems.hex_53.hex_99.Thm_OAI_QuantitativeVanDerWaerden_uniformTarget_lt_one_eighth
set_option autoImplicit false
set_option maxHeartbeats 2000000

open OAI.QuantitativeVanDerWaerden in
theorem solution {c : ℚ} (hc : c < 1 / 8) :
    BigOSpeedrun.VanDerWaerden.Bound c := by
  apply uniformTarget_lt_one_eighth (c := (c:ℝ))
  simpa using (Rat.cast_lt (K := ℝ)).mpr hc
