-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds06
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.090243+00:00
-- url     : https://prove2.me/submissions/03f5f48d-b379-48ec-82b1-ec4183c5286f

import Mathlib
import Definitions.hex_b2.hex_f1.Def_TaoFivePrimes_RHHighFFTInputR06
import Definitions.hex_20.hex_c8.Def_TaoFivePrimes_RHHighFFTInputI06
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR06.rows,RHHighFFTInputI06.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
