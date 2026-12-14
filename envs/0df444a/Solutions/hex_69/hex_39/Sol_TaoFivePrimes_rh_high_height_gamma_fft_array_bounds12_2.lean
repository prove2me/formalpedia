-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.125557+00:00
-- url     : https://prove2.me/submissions/6abe7810-3549-4825-aaad-7077e679a9fa

import Mathlib
import Definitions.hex_b2.hex_5d.Def_TaoFivePrimes_RHHighFFTInputR12
import Definitions.hex_71.hex_6b.Def_TaoFivePrimes_RHHighFFTInputI12
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR12.rows,RHHighFFTInputI12.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
