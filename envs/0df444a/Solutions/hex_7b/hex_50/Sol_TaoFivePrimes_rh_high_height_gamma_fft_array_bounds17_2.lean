-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds17
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.82301+00:00
-- url     : https://prove2.me/submissions/aafdbc27-d6c4-4972-8fc4-37e7de3997c8

import Mathlib
import Definitions.hex_5d.hex_1f.Def_TaoFivePrimes_RHHighFFTInputR17
import Definitions.hex_a4.hex_2f.Def_TaoFivePrimes_RHHighFFTInputI17
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR17.rows,RHHighFFTInputI17.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
